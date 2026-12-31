#!/usr/bin/env python3
"""Master end-to-end verification suite and shared integrity guards for the 2D MHD CAP repository.

Verifies:
  1. All 14 Theorem 1 whole-plane certificates (12 distinct eigenpairs, 11 magnetized)
     via plane_mhd_verifier.py + plane_profile_gate.py + exact rational radii check.
  2. All 4 Theorem 3b finite-dissipation disk certificates via disk_mhd_verifier.py
     + exact rational radii check + 60-dps radial check + exact rational residuals.
  3. All 9 Theorem 3a variational tearing trial pairs via tearing_variational_cert.py.
  4. Independent rational disk inverse tail audit (modes m = 2, 3 through degree 500).
  5. Exact consistency with shipped certs/reference_data/verified_summary.json and
     certs/reference_data/disk_exact_polynomials.json (strictly read-only).
  6. Hostile negative controls across math, JSON, UTF-8, ORCID, metadata, Lean, and manifest checks.
  7. Post-semantic release integrity audit: single-read byte cache, closed-schema .zenodo.json,
     Lean source audit, recursive tree/symlink/surplus-.lean scan, SHA256SUMS, pinned immutable
     release digests, and PNG structural validation.
"""

from __future__ import annotations

import ast
import hashlib
import io
import json
import math
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
import unicodedata
import zlib
from concurrent.futures import ProcessPoolExecutor, as_completed
from copy import deepcopy
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_k] = "1"

VERIFIERS_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFIERS_DIR.parent

PLANE_ORDER = (
    "pc1_euler_beta0",
    "pc2_mhd_beta010",
    "m2_b000",
    "m2_b005",
    "m2_b010",
    "m2_b015",
    "m2_b020",
    "m2_b025",
    "m2_b030",
    "m2_b035",
    "m2_b040",
    "m2_b0414",
    "m2_rev010",
    "m3_k10_b010",
)
DISK_ORDER = ("shear_stressfree", "shear_noslip", "tear_stressfree", "tear_noslip")

_FORBIDDEN_TEXT_CHARS = (
    "\x00",
    "\r",
    "\x0b",
    "\x0c",
    "\x1c",
    "\x1d",
    "\x1e",
    "\x85",
    "\u2028",
    "\u2029",
)

_ASCII_ORCID_RE = re.compile(r"[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]", flags=re.ASCII)
_ASCII_SCALAR_RE = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)",
    flags=re.ASCII,
)
_SHA256_LINE_RE = re.compile(r"([0-9a-f]{64})  ([^\x00\r\n]+)", flags=re.ASCII)

EXPECTED_ZENODO = {
    "title": (
        "Rigorous Computer-Assisted Proofs of 2D Incompressible MHD Spectral Instability, "
        "Resistive Tearing Modes, and Forced Hypodissipative Leray-Hopf Non-Uniqueness"
    ),
    "upload_type": "dataset",
    "description": (
        "Computer-assisted proofs, exact rational/Arb certificates, standalone python-flint "
        "verifiers, analytical PDE proofs, and Lean 4.37.1 structural formalization for 2D "
        "incompressible magnetohydrodynamics on R^2 and the unit disk. Includes 14 whole-plane "
        "ideal MHD eigenpair certificates covering 12 distinct unstable eigenpairs (11 magnetized, "
        "including 10 sampled beta values along the Howard-Gupta stabilization branch), 4 "
        "finite-dissipation disk MHD eigenpair enclosures at nu = eta = 1e-3 (stress-free and "
        "no-slip shear and purely magnetic tearing modes), 9 exact dyadic variational tearing "
        "trial-pair certificates establishing instability for nu*eta <= 4e-5 on the Bessel "
        "equilibrium, a self-contained proof of forced 2D hypodissipative MHD Leray-Hopf "
        "non-uniqueness for gamma in (1/2, 1), and 13 kernel-checked Lean 4.37.1 structural "
        "algebraic lemmas."
    ),
    "creators": [
        {
            "name": "Lyle, Wayde",
            "affiliation": "Independent (Isle of Man)",
            "orcid": "0009-0002-3379-4540",
        }
    ],
    "license": "MIT",
    "version": "v1.0.1",
    "keywords": [
        "magnetohydrodynamics",
        "spectral instability",
        "resistive tearing",
        "Leray-Hopf non-uniqueness",
        "computer-assisted proof",
        "python-flint",
        "Lean 4",
    ],
}

EXPECTED_LEAN_THEOREMS = frozenset(
    {
        "fourthGap",
        "diskCancellation",
        "fourthStrict",
        "fourthPower",
        "parityStep",
        "parityBoundAll",
        "parityBound",
        "firstFactor",
        "risingSum",
        "diskTelescoping",
        "magneticSquare",
        "radiiPolynomial",
        "magneticField",
    }
)

IMMUTABLE_FILE_SHA256: dict[str, str] = {
    ".gitignore": "03675cdbb4fff95c51491a13c86735e0b6b9fd10359d1dc5d6f074b7bd6de5a1",
    "CITATION.cff": "fc238d3950a55cd31afee8e88d04c8493302c5117d0b71f4ac24bf344d424504",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "74bfc5ddfe3172882b76a4804ab2b8759bcba04078a05990ec98090e2199493c",
    "certs/disk/shear_noslip.json": "ea3c02d89610245e7c688b50117e6fafe14b7e6b2a346fb0a5c141b35d2eee44",
    "certs/disk/shear_stressfree.json": "d80139a541a6204a4352a18dc67656fbae60ec5e2df62926ed2a4b2a11c8887b",
    "certs/disk/tear_noslip.json": "06cce39978c8dd830a77222a078d6ea3c1caab5019eac50b7d177d0a42d5cc5b",
    "certs/disk/tear_stressfree.json": "327391d1999876f426f89a1e0ad175fd79fdc3eb9f338863e0268578bd0619dd",
    "certs/plane/m2_b000.json": "0ab40b53ddbc2dd3637a4df86ff66b253b69e6341323c8ac0fd44cb9f4d6ddd6",
    "certs/plane/m2_b005.json": "305817d8628df0d3c645cb1217094bf054c33c1b502afe37d414d8a85c7b00a4",
    "certs/plane/m2_b010.json": "f95b5bab49f3495e204be8159641527d9e90e96314d007f18e07c3537e548e12",
    "certs/plane/m2_b015.json": "e8994c1b4a2c480f6253d3368f70597a8e6247d2b013584191441f7e0b9f61d2",
    "certs/plane/m2_b020.json": "4b05633f90d18918ab22936c7efa6f716bafc1717764b6ed6fd55cbc67687825",
    "certs/plane/m2_b025.json": "a16b788da80d1acc122cf72931dd636ec2ae64d3a4728c90443c0289f446d1c5",
    "certs/plane/m2_b030.json": "e02f649f05daee296dfc032f5f0cead39a2adaea0cbbd22a142cf07e5778007a",
    "certs/plane/m2_b035.json": "e9e64f46a73249c4f3787f6e82e30d0a7d6038b8e1555f760bc00567d4a4d5d9",
    "certs/plane/m2_b040.json": "b59e6c4d42982b13e5556d9c7279bcdad78aeee38b8fae8b14d3ecc032939139",
    "certs/plane/m2_b0414.json": "7738b66a4a569602174d8f2f24f719fa171df48dbaffd2ab78c1bc9ddb207809",
    "certs/plane/m2_rev010.json": "161204357a566724474abef74b9ccfffe8f21f07bfb5ee7aaa83e366a12e6db8",
    "certs/plane/m3_k10_b010.json": "d4919656e03d33eb9e488c5c003d6f568eca894a9121b2367ddc840d897fefc1",
    "certs/plane/pc1_euler_beta0.json": "21a26d763b53be9cb89e64768beaceebd210b1c9a8ed9ac8e0f3d793a4f564d9",
    "certs/plane/pc2_mhd_beta010.json": "b1adf8582860141c33546708a321190b8d0082500bc45d379af99b8c6e54af7e",
    "certs/reference_data/branch0_numerical.json": "a599a8a91cc0990b568a6e44f04153e88572ef5a039eae3698575743b3192646",
    "certs/reference_data/branch1_numerical.json": "34b1eae4fccc236200589cebe5c69d074cde55b7ead67554bf71bc0707fc661b",
    "certs/reference_data/disk_exact_polynomials.json": "e538dfc75b6398354b4e99e54decb75908fa35f2cc57c81700b8f7d10d1bf76c",
    "certs/reference_data/verified_summary.json": "7b6e1e2909636f6c118f32869b0d54e48dcd297ac90ef610e2ee723ecbb322f2",
    "certs/tearing/tearing_certs.json": "bc947ba2ac976c67aee38007106dbb9ba1d19c176b550f573a10bed0f6a6b905",
    "figures/fig1_howard_gupta_and_cap_summary.png": "88dfcf1ff6432675ed78ba75f40480bbedbbda9267899ffe49344679d8da29d6",
    "figures/fig2_resistive_tearing_and_disk_cap.png": "f69ac1f957eaf731afdf57c9d4da1d11afd11f84956b7c76f539a4bcb3073b93",
    "lean/MHD2DCAP.lean": "56dd1b1d4a974cb584e6059a10a8e08f41c68aeb25dd187a832141f200672952",
    "lean/lakefile.lean": "64baca779cc40f7597eeb835ab644e2ec3a6939bb89361285fbc3bd1a02ee6dc",
    "lean/lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "paper/COMPLETE_PROOFS.md": "41ac2e402ca3841bc7790d89f19bfdefee6c15351a867ec824001cf913d0930d",
    "paper/DISK_CAP_PROOFS.md": "df44998861282beacc891a26ed8dfff575f05dbd898cdd1b45be5520af5a0d89",
    "paper/MANUSCRIPT.md": "c9481078321f749bfc72630a0e7c9f008d34f9ba8b531be3dbdd26ddea4510dd",
}

PYTHON_SCRIPTS = (
    "scripts/generate_figures.py",
    "verifiers/disk_exact_residuals.py",
    "verifiers/disk_mhd_verifier.py",
    "verifiers/disk_radial_check.py",
    "verifiers/disk_tail_audit.py",
    "verifiers/plane_mhd_verifier.py",
    "verifiers/plane_profile_gate.py",
    "verifiers/tearing_variational_cert.py",
    "verifiers/verify_all.py",
)

EXPECTED_MANIFEST_FILES = tuple(sorted(set(IMMUTABLE_FILE_SHA256) | {".zenodo.json"} | set(PYTHON_SCRIPTS)))
EXPECTED_REPO_FILES = frozenset(EXPECTED_MANIFEST_FILES) | {"SHA256SUMS"}
EXPECTED_REPO_DIRS = frozenset(
    {
        "",
        "certs",
        "certs/disk",
        "certs/plane",
        "certs/reference_data",
        "certs/tearing",
        "figures",
        "lean",
        "paper",
        "scripts",
        "verifiers",
    }
)

NO_TRAILING_LF_IMMUTABLE = frozenset(
    {
        "certs/plane/pc1_euler_beta0.json",
        "certs/plane/pc2_mhd_beta010.json",
        "certs/reference_data/branch0_numerical.json",
        "certs/reference_data/branch1_numerical.json",
        "certs/tearing/tearing_certs.json",
    }
)

PNG_FILES = frozenset(
    {
        "figures/fig1_howard_gupta_and_cap_summary.png",
        "figures/fig2_resistive_tearing_and_disk_cap.png",
    }
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def require(cond: bool, msg: str) -> None:
    _require(cond, msg)


def is_exact_int(val: Any) -> bool:
    return type(val) is int


def python_cmd(*args: str) -> list[str]:
    cmd = [sys.executable, "-B"]
    if sys.flags.optimize >= 2:
        cmd.append("-OO")
    elif sys.flags.optimize == 1:
        cmd.append("-O")
    cmd.extend(args)
    return cmd


def _macos_os_prefix_target(comp: str) -> str | None:
    if sys.platform != "darwin" or comp not in ("tmp", "var", "etc"):
        return None
    link_path = "/" + comp
    try:
        st = os.lstat(link_path)
    except OSError:
        return None
    if not stat.S_ISLNK(st.st_mode):
        return None
    try:
        target = os.readlink(link_path)
    except OSError:
        return None
    if target in (f"private/{comp}", f"/private/{comp}"):
        return f"/private/{comp}"
    return None


def _validate_existing_base_dir(base_dir: str) -> str:
    _require(isinstance(base_dir, str) and len(base_dir) > 0, "Base directory must be non-empty string")
    _check_clean_str(base_dir, "base_dir", allow_controls=True)
    _require(base_dir.startswith("/"), f"Base directory must be absolute: {base_dir!r}")
    parts = [p for p in base_dir.split("/") if p != ""]
    cur = "/"
    start = 0
    if parts:
        mapped = _macos_os_prefix_target(parts[0])
        if mapped is not None:
            cur = mapped
            start = 1
    for comp in parts[start:]:
        _require(comp not in (".", ".."), f"Non-normalized base directory: {base_dir!r}")
        nxt = os.path.join(cur, comp)
        st = os.lstat(nxt)
        _require(not stat.S_ISLNK(st.st_mode), f"Symlink component rejected in base path: {nxt!r}")
        _require(stat.S_ISDIR(st.st_mode), f"Non-directory component in base path: {nxt!r}")
        cur = nxt
    return cur


def resolve_safe_path(
    raw_path: str | os.PathLike[str],
    *,
    allow_missing_tail: bool = False,
) -> tuple[Path, Path, list[str]]:
    """Walk raw POSIX path components BEFORE lexical collapsing, rejecting symlinks and non-dir '..'."""
    path_str = os.fspath(raw_path)
    _require(isinstance(path_str, str) and len(path_str) > 0, "Path must be a non-empty string")
    _check_clean_str(path_str, "path", allow_controls=True)

    if path_str.startswith("/"):
        parts = [p for p in path_str.split("/") if p != ""]
        cur = "/"
        idx = 0
        if parts:
            mapped = _macos_os_prefix_target(parts[0])
            if mapped is not None:
                cur = mapped
                idx = 1
        rem_parts = parts[idx:]
    else:
        cur = _validate_existing_base_dir(os.getcwd())
        rem_parts = [p for p in path_str.split("/") if p != ""]

    for i, comp in enumerate(rem_parts):
        if comp == ".":
            st_cur = os.lstat(cur)
            _require(
                not stat.S_ISLNK(st_cur.st_mode) and stat.S_ISDIR(st_cur.st_mode),
                f"Cannot traverse '.' from non-directory: {cur!r}",
            )
            continue
        if comp == "..":
            st_cur = os.lstat(cur)
            _require(
                not stat.S_ISLNK(st_cur.st_mode) and stat.S_ISDIR(st_cur.st_mode),
                f"Cannot traverse '..' from non-directory: {cur!r}",
            )
            cur = os.path.dirname(cur)
            continue
        nxt = os.path.join(cur, comp)
        try:
            st = os.lstat(nxt)
        except FileNotFoundError:
            _require(allow_missing_tail, f"Path component does not exist: {nxt}")
            tail: list[str] = []
            for tail_comp in rem_parts[i:]:
                _require(
                    tail_comp not in ("", ".", ".."),
                    f"Traversal component {tail_comp!r} after missing path in {path_str!r}",
                )
                tail.append(tail_comp)
            return Path(os.path.join(cur, *tail)), Path(cur), tail
        _require(not stat.S_ISLNK(st.st_mode), f"Symlink path component rejected: {nxt}")
        cur = nxt

    return Path(cur), Path(cur), []


def check_no_symlink_ancestors(path: Path, *, allow_missing_tail: bool = False) -> None:
    resolve_safe_path(path, allow_missing_tail=allow_missing_tail)


def read_regular_file_bytes(path: Path) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(os.fspath(path), flags)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Not a regular file: {path}")
        chunks: list[bytes] = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _check_clean_str(text: str, label: str, *, allow_controls: bool = False) -> None:
    if "\x00" in text:
        raise ValueError(f"NUL character rejected in {label}")
    if not allow_controls:
        for ch in _FORBIDDEN_TEXT_CHARS:
            if ch in text:
                raise ValueError(f"Forbidden control/line-separator U+{ord(ch):04X} in {label}")
    for ch in text:
        code = ord(ch)
        if 0xD800 <= code <= 0xDFFF:
            raise ValueError(f"Unpaired UTF-16 surrogate U+{code:04X} in {label}")


def decode_strict_utf8(raw: bytes, label: str = "input", *, require_trailing_lf: bool = True) -> str:
    _require(isinstance(raw, (bytes, bytearray)), f"Expected raw bytes for {label}")
    _require(len(raw) > 0, f"Empty file rejected: {label}")
    _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM rejected: {label}")
    _require(b"\x00" not in raw, f"NUL byte rejected: {label}")
    _require(b"\r" not in raw, f"CR byte rejected: {label}")
    try:
        text = bytes(raw).decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"Invalid UTF-8 in {label}: {exc}") from exc
    _check_clean_str(text, label, allow_controls=False)
    if require_trailing_lf:
        _require(text.endswith("\n"), f"Missing trailing LF in {label}")
    return text


def split_lf_lines(text: str, label: str = "input") -> list[str]:
    _require(text.endswith("\n"), f"Missing trailing LF in {label}")
    return text[:-1].split("\n")


def _validate_json_tree(obj: Any, label: str) -> None:
    stack: list[Any] = [obj]
    while stack:
        cur = stack.pop()
        t = type(cur)
        if t is dict:
            for k, v in cur.items():
                _require(type(k) is str, f"Non-string JSON object key in {label}")
                _check_clean_str(k, label, allow_controls=True)
                stack.append(v)
        elif t is list:
            stack.extend(cur)
        elif t is str:
            _check_clean_str(cur, label, allow_controls=True)
        elif t is float:
            _require(math.isfinite(cur), f"Nonfinite float in {label}")
            _require(not (cur == 0.0 and math.copysign(1.0, cur) < 0.0), f"Negative zero float in {label}")
        elif t is Decimal:
            _require(cur.is_finite(), f"Nonfinite Decimal in {label}")
            _require(not (cur == 0 and cur.is_signed()), f"Negative zero Decimal in {label}")
        elif t in (int, bool) or cur is None:
            continue
        else:
            raise ValueError(f"Unsupported JSON value type {t.__name__} in {label}")


def loads_strict_json(
    raw: bytes,
    label: str = "json",
    *,
    float_mode: str = "decimal",
    require_trailing_lf: bool = True,
) -> Any:
    text = decode_strict_utf8(raw, label, require_trailing_lf=require_trailing_lf)

    def _parse_constant(tok: str) -> Any:
        raise ValueError(f"Nonfinite JSON constant {tok!r} in {label}")

    def _parse_int(tok: str) -> int:
        val = int(tok)
        _require(not (tok.startswith("-") and val == 0), f"Negative zero integer {tok!r} in {label}")
        return val

    def _parse_float(tok: str) -> Any:
        try:
            dec = Decimal(tok)
        except InvalidOperation as exc:
            raise ValueError(f"Invalid JSON float {tok!r} in {label}") from exc
        _require(dec.is_finite(), f"Nonfinite JSON float {tok!r} in {label}")
        _require(not (dec == 0 and tok.startswith("-")), f"Negative zero JSON float {tok!r} in {label}")
        flt = float(tok)
        _require(math.isfinite(flt), f"JSON float overflow {tok!r} in {label}")
        _require(not (dec != 0 and flt == 0.0), f"JSON float underflow {tok!r} in {label}")
        _require(not (flt == 0.0 and math.copysign(1.0, flt) < 0.0), f"Negative zero JSON float {tok!r} in {label}")
        if float_mode == "reject":
            raise ValueError(f"JSON float literal not permitted ({tok!r}) in {label}")
        if float_mode == "float":
            return flt
        if float_mode == "decimal":
            return dec
        raise ValueError(f"Unknown float_mode: {float_mode!r}")

    def _object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _check_clean_str(k, label, allow_controls=True)
            if k in out:
                raise ValueError(f"Duplicate JSON key {k!r} in {label}")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            text,
            parse_constant=_parse_constant,
            parse_int=_parse_int,
            parse_float=_parse_float,
            object_pairs_hook=_object_pairs,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON syntax in {label}: {exc}") from exc
    _validate_json_tree(parsed, label)
    return parsed


def load_strict_json_file(
    path: Path,
    *,
    float_mode: str = "decimal",
    require_trailing_lf: bool = True,
) -> Any:
    raw = read_regular_file_bytes(path)
    return loads_strict_json(raw, str(path), float_mode=float_mode, require_trailing_lf=require_trailing_lf)


def dumps_strict_json(obj: Any, **kwargs: Any) -> str:
    _validate_json_tree(obj, "json_output")
    kwargs["allow_nan"] = False
    return json.dumps(obj, **kwargs)


def parse_strict_ascii_fraction(val: Any, label: str = "scalar") -> Fraction:
    if type(val) is int:
        return Fraction(val)
    if type(val) is str:
        _require(_ASCII_SCALAR_RE.fullmatch(val) is not None, f"Invalid ASCII rational/decimal string {val!r} in {label}")
        try:
            return Fraction(val)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Invalid rational value {val!r} in {label}: {exc}") from exc
    raise ValueError(f"Expected rational string or integer in {label}")


def validate_orcid(orcid: str) -> None:
    _require(type(orcid) is str, "ORCID must be a string")
    _require(_ASCII_ORCID_RE.fullmatch(orcid) is not None, f"Invalid ORCID syntax: {orcid!r}")
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:15]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected = "X" if result == 10 else str(result)
    _require(digits[15] == expected, f"ORCID ISO 7064 MOD 11-2 checksum mismatch: {orcid!r}")


def validate_zenodo_bytes(raw: bytes) -> dict[str, Any]:
    obj = loads_strict_json(raw, ".zenodo.json", float_mode="reject", require_trailing_lf=True)
    _require(type(obj) is dict, ".zenodo.json must be a JSON object")
    expected_keys = set(EXPECTED_ZENODO)
    _require(set(obj) == expected_keys, f".zenodo.json keys mismatch: {sorted(obj)}")
    for key in ("title", "upload_type", "description", "license", "version"):
        _require(type(obj[key]) is str and obj[key] == EXPECTED_ZENODO[key], f".zenodo.json field {key!r} mismatch")
    _require(
        type(obj["keywords"]) is list
        and all(type(x) is str for x in obj["keywords"])
        and obj["keywords"] == EXPECTED_ZENODO["keywords"],
        ".zenodo.json keywords mismatch",
    )
    creators = obj["creators"]
    _require(type(creators) is list and len(creators) == 1, ".zenodo.json must list exactly one creator")
    creator = creators[0]
    expected_creator = EXPECTED_ZENODO["creators"][0]
    _require(type(creator) is dict and set(creator) == set(expected_creator), ".zenodo.json creator keys mismatch")
    for k in ("name", "affiliation", "orcid"):
        _require(type(creator[k]) is str and creator[k] == expected_creator[k], f".zenodo.json creator {k!r} mismatch")
    validate_orcid(creator["orcid"])
    canonical = (dumps_strict_json(obj, indent=2) + "\n").encode("utf-8")
    _require(raw == canonical, ".zenodo.json is not canonically formatted")
    return obj


def _strip_lean_comments_and_check_strings(text: str, label: str) -> str:
    """Strip Lean line and nested block comments while rejecting interpolated strings and unclosed comments."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if ch == "\\":
                _require(i + 1 < n, f"Unterminated escape in {label}")
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch in ("s", "m", "f") and nxt == "!" and i + 2 < n and text[i + 2] == '"':
            raise ValueError(f"Interpolated string literal rejected in {label}")
        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue
        out.append(ch)
        i += 1
    _require(block_depth == 0, f"Unclosed block comment in {label}")
    _require(not in_string, f"Unclosed string literal in {label}")
    return "".join(out)


def validate_lean_source_text(text: str, label: str = "lean/MHD2DCAP.lean") -> None:
    stripped = _strip_lean_comments_and_check_strings(text, label)
    tokens = re.findall(r"#?[A-Za-z_][A-Za-z0-9_'.]*", stripped)
    forbidden_tokens = {
        "sorry",
        "admit",
        "axiom",
        "native_decide",
        "sorryAx",
        "lcProof",
        "unsafe",
        "partial",
        "opaque",
        "implemented_by",
        "extern",
        "dbg_trace",
        "ofReduceBool",
        "trustCompiler",
        "macro",
        "elab",
        "syntax",
        "initialize",
        "#eval",
        "run_cmd",
    }
    for tok in tokens:
        base = tok.split(".")[-1]
        _require(tok not in forbidden_tokens and base not in forbidden_tokens, f"Forbidden Lean token {tok!r} in {label}")

    public_theorems: list[str] = []
    printed_axioms: list[str] = []
    idx = 0
    while idx < len(tokens):
        tok = tokens[idx]
        if tok == "theorem":
            _require(idx + 1 < len(tokens), f"Dangling theorem keyword in {label}")
            prev = tokens[idx - 1] if idx > 0 else ""
            if prev != "private":
                public_theorems.append(tokens[idx + 1])
            idx += 2
            continue
        if tok == "#print":
            _require(idx + 2 < len(tokens) and tokens[idx + 1] == "axioms", f"Unexpected #print directive in {label}")
            printed_axioms.append(tokens[idx + 2])
            idx += 3
            continue
        _require(tok != "axioms", f"Unexpected standalone axioms token in {label}")
        idx += 1

    _require(len(public_theorems) == len(set(public_theorems)), f"Duplicate public theorem in {label}")
    _require(
        set(public_theorems) == EXPECTED_LEAN_THEOREMS,
        f"Public Lean theorem set mismatch in {label}: got {sorted(public_theorems)}",
    )
    _require(
        set(printed_axioms) == EXPECTED_LEAN_THEOREMS and len(printed_axioms) == len(EXPECTED_LEAN_THEOREMS),
        f"Missing or duplicate #print axioms in {label}",
    )


def validate_python_ast_text(text: str, label: str) -> None:
    try:
        tree = ast.parse(text, filename=label)
    except SyntaxError as exc:
        raise ValueError(f"Syntax error in {label}: {exc}") from exc
    banned_name = "__" + "debug__"
    banned_attr = "split" + "lines"
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"ast.Assert rejected in {label}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == banned_name:
            raise ValueError(f"Forbidden debug flag check in {label}:{node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr == banned_attr:
            raise ValueError(f"Forbidden line-split helper in {label}:{node.lineno}")


def validate_png_bytes(data: bytes, label: str, *, max_bytes: int = 150 * 1024, check_pil: bool = True) -> tuple[int, int]:
    _require(isinstance(data, (bytes, bytearray)), f"PNG data must be bytes: {label}")
    raw = bytes(data)
    _require(0 < len(raw) <= max_bytes, f"PNG size out of bounds ({len(raw)} bytes) in {label}")
    _require(raw[:8] == b"\x89PNG\r\n\x1a\n", f"Invalid PNG magic in {label}")

    offset = 8
    n = len(raw)
    ihdr_count = 0
    iend_count = 0
    plte_seen = False
    plte_entries: int | None = None
    idat_state = 0  # 0=before, 1=active, 2=finished
    idat_chunks: list[bytes] = []
    width = height = bit_depth = color_type = interlace = 0
    valid_bit_depths = {
        0: {1, 2, 4, 8, 16},
        2: {8, 16},
        3: {1, 2, 4, 8},
        4: {8, 16},
        6: {8, 16},
    }
    channels_map = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
    critical_chunks = {b"IHDR", b"PLTE", b"IDAT", b"IEND"}

    while offset < n:
        _require(iend_count == 0, f"Trailing data after IEND in {label}")
        _require(offset + 12 <= n, f"Truncated PNG chunk header in {label}")
        length = struct.unpack(">I", raw[offset : offset + 4])[0]
        _require(length <= 0x7FFFFFFF, f"Invalid PNG chunk length in {label}")
        chunk_type = raw[offset + 4 : offset + 8]
        _require(all((65 <= b <= 90) or (97 <= b <= 122) for b in chunk_type), f"Invalid PNG chunk type in {label}")
        data_start = offset + 8
        data_end = data_start + length
        crc_end = data_end + 4
        _require(crc_end <= n, f"Truncated PNG chunk payload in {label}")
        chunk_data = raw[data_start:data_end]
        expected_crc = struct.unpack(">I", raw[data_end:crc_end])[0]
        actual_crc = zlib.crc32(chunk_type + chunk_data) & 0xFFFFFFFF
        _require(actual_crc == expected_crc, f"PNG CRC mismatch in {chunk_type.decode('ascii')} of {label}")

        if (chunk_type[0] & 0x20) == 0:
            _require(chunk_type in critical_chunks, f"Unknown critical PNG chunk {chunk_type!r} in {label}")

        if offset == 8:
            _require(chunk_type == b"IHDR", f"First PNG chunk must be IHDR in {label}")
        if chunk_type == b"IHDR":
            ihdr_count += 1
            _require(ihdr_count == 1 and length == 13, f"Invalid or duplicate IHDR in {label}")
            width, height, bit_depth, color_type, comp_method, filt_method, interlace = struct.unpack(
                ">IIBBBBB", chunk_data
            )
            _require(width > 0 and height > 0, f"Nonpositive PNG dimensions in {label}")
            _require(comp_method == 0 and filt_method == 0 and interlace in (0, 1), f"Invalid PNG IHDR methods in {label}")
            _require(
                color_type in valid_bit_depths and bit_depth in valid_bit_depths[color_type],
                f"Invalid PNG color_type/bit_depth ({color_type}, {bit_depth}) in {label}",
            )
        elif chunk_type == b"PLTE":
            _require(idat_state == 0 and not plte_seen, f"Invalid PLTE placement in {label}")
            _require(color_type in (2, 3, 6), f"PLTE chunk forbidden for color_type {color_type} in {label}")
            max_plte = 3 * (1 << bit_depth) if color_type == 3 else 3 * 256
            _require(length > 0 and length % 3 == 0 and length <= max_plte, f"Invalid PLTE length in {label}")
            plte_seen = True
            plte_entries = length // 3
        elif chunk_type == b"IDAT":
            _require(idat_state != 2, f"Non-contiguous IDAT chunks in {label}")
            idat_state = 1
            idat_chunks.append(chunk_data)
        else:
            if idat_state == 1:
                idat_state = 2
            if chunk_type == b"IEND":
                iend_count += 1
                _require(length == 0, f"Nonempty IEND chunk in {label}")
        offset = crc_end

    _require(ihdr_count == 1 and iend_count == 1 and offset == n, f"Incomplete PNG chunk stream in {label}")
    _require(len(idat_chunks) > 0, f"Missing IDAT chunks in {label}")
    if color_type == 3:
        _require(plte_seen and plte_entries is not None, f"Indexed PNG missing PLTE in {label}")

    decomp = zlib.decompressobj()
    try:
        scanlines = decomp.decompress(b"".join(idat_chunks)) + decomp.flush()
    except zlib.error as exc:
        raise ValueError(f"PNG IDAT zlib decompression failed in {label}: {exc}") from exc
    _require(decomp.eof and len(decomp.unused_data) == 0, f"Corrupt or trailing zlib stream in {label}")

    channels = channels_map[color_type]
    if interlace == 0:
        stride = 1 + (width * channels * bit_depth + 7) // 8
        _require(len(scanlines) == height * stride, f"PNG scanline length mismatch in {label}")
        for row in range(height):
            filt = scanlines[row * stride]
            _require(0 <= filt <= 4, f"Invalid PNG scanline filter {filt} in {label}")
    else:
        adam7 = ((0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2))
        pos = 0
        for x0, y0, dx, dy in adam7:
            pw = (width - x0 + dx - 1) // dx if width > x0 else 0
            ph = (height - y0 + dy - 1) // dy if height > y0 else 0
            if pw == 0 or ph == 0:
                continue
            stride = 1 + (pw * channels * bit_depth + 7) // 8
            _require(pos + ph * stride <= len(scanlines), f"Truncated Adam7 scanlines in {label}")
            for row in range(ph):
                filt = scanlines[pos + row * stride]
                _require(0 <= filt <= 4, f"Invalid Adam7 filter {filt} in {label}")
            pos += ph * stride
        _require(pos == len(scanlines), f"Trailing Adam7 scanline bytes in {label}")

    if check_pil:
        from PIL import Image

        with Image.open(io.BytesIO(raw)) as im:
            im.verify()
        with Image.open(io.BytesIO(raw)) as im:
            im.load()
            _require(im.size == (width, height), f"PIL dimensions mismatch in {label}")
            if color_type == 3:
                _require(im.mode == "P", f"Indexed PNG mode mismatch in {label}: {im.mode!r}")
                pal = im.getpalette()
                _require(pal is not None and len(pal) == plte_entries * 3, f"Indexed PNG palette length mismatch in {label}")
                lo_idx, hi_idx = im.getextrema()
                _require(0 <= lo_idx <= hi_idx < plte_entries, f"Indexed PNG pixel index out of range in {label}")

    return width, height


@dataclass(frozen=True)
class RepoSnapshot:
    repo_root: Path
    bytes_cache: dict[str, bytes]
    found_files: frozenset[str]
    found_dirs: frozenset[str]

    def get_bytes(self, rel_path: str) -> bytes:
        if rel_path not in self.bytes_cache:
            raise ValueError(f"Missing repository file: {rel_path}")
        return self.bytes_cache[rel_path]


_GIT_TOP_ALLOWED_FILES = frozenset(
    {
        "HEAD",
        "ORIG_HEAD",
        "FETCH_HEAD",
        "MERGE_HEAD",
        "CHERRY_PICK_HEAD",
        "REVERT_HEAD",
        "COMMIT_EDITMSG",
        "MERGE_MSG",
        "MERGE_MODE",
        "SQUASH_MSG",
        "AUTO_MERGE",
        "config",
        "description",
        "index",
        "packed-refs",
        "shallow",
        "commondir",
        "gitdir",
        "gc.log",
        "gc.pid",
        "index.lock",
        "HEAD.lock",
        "config.lock",
    }
)
_GIT_TOP_ALLOWED_DIRS = frozenset(
    {"branches", "hooks", "info", "logs", "objects", "refs", "rr-cache", "rebase-merge", "rebase-apply", "modules"}
)
_HEX40_RE = re.compile(r"^[0-9a-f]{40}$", flags=re.ASCII)
_HEX2_RE = re.compile(r"^[0-9a-f]{2}$", flags=re.ASCII)
_HEX38_RE = re.compile(r"^[0-9a-f]{38}$", flags=re.ASCII)


def _validate_git_ref_name(ref_name: str) -> None:
    _require(ref_name.startswith("refs/"), f"Invalid .git ref target: {ref_name!r}")
    _require(not ref_name.endswith("/"), f"Trailing slash in .git ref: {ref_name!r}")
    _require("\\" not in ref_name and "@{" not in ref_name, f"Invalid sequence in .git ref: {ref_name!r}")
    segs = ref_name.split("/")
    _require(len(segs) >= 2, f"Too few segments in .git ref: {ref_name!r}")
    for seg in segs:
        _require(
            seg not in ("", ".", "..")
            and ".." not in seg
            and not seg.startswith(".")
            and not seg.endswith(".")
            and not seg.endswith(".lock"),
            f"Unsafe segment in .git ref: {ref_name!r}",
        )
        for ch in seg:
            code = ord(ch)
            _require(code >= 0x21 and code != 0x7F and ch not in " ~^:?*[\\", f"Illegal character in .git ref: {ref_name!r}")


def validate_git_dir(git_dir: Path) -> None:
    try:
        st = os.lstat(git_dir)
    except OSError as exc:
        raise ValueError(f"Invalid .git directory {git_dir}: {exc}") from exc
    _require(not stat.S_ISLNK(st.st_mode) and stat.S_ISDIR(st.st_mode), f"Invalid .git directory: {git_dir}")

    try:
        head_raw = read_regular_file_bytes(git_dir / "HEAD")
    except OSError as exc:
        raise ValueError(f"Missing or unreadable .git/HEAD: {exc}") from exc
    head_text = decode_strict_utf8(head_raw, ".git/HEAD", require_trailing_lf=True)
    head_lines = split_lf_lines(head_text, ".git/HEAD")
    _require(len(head_lines) == 1, ".git/HEAD must contain exactly one line")
    head_line = head_lines[0]
    if head_line.startswith("ref: "):
        _validate_git_ref_name(head_line[5:])
    else:
        _require(_HEX40_RE.fullmatch(head_line) is not None, f"Invalid detached .git/HEAD: {head_line!r}")

    try:
        cfg_raw = read_regular_file_bytes(git_dir / "config")
    except OSError as exc:
        raise ValueError(f"Missing or unreadable .git/config: {exc}") from exc
    cfg_text = decode_strict_utf8(cfg_raw, ".git/config", require_trailing_lf=False)
    _require("[core]" in cfg_text, ".git/config missing [core] section")

    for sub in ("objects", "refs"):
        try:
            sst = os.lstat(git_dir / sub)
        except OSError as exc:
            raise ValueError(f"Missing .git/{sub} directory: {exc}") from exc
        _require(not stat.S_ISLNK(sst.st_mode) and stat.S_ISDIR(sst.st_mode), f"Invalid .git/{sub} directory")

    for entry in sorted(os.listdir(git_dir)):
        full = git_dir / entry
        est = os.lstat(full)
        _require(not stat.S_ISLNK(est.st_mode), f"Symlink entry rejected inside .git: {entry!r}")
        if stat.S_ISDIR(est.st_mode):
            _require(entry in _GIT_TOP_ALLOWED_DIRS, f"Unexpected top-level directory in .git: {entry!r}")
        elif stat.S_ISREG(est.st_mode):
            _require(entry in _GIT_TOP_ALLOWED_FILES, f"Unexpected top-level file in .git: {entry!r}")
        else:
            raise ValueError(f"Non-regular entry rejected inside .git: {entry!r}")

    objects_dir = git_dir / "objects"
    for entry in sorted(os.listdir(objects_dir)):
        full = objects_dir / entry
        est = os.lstat(full)
        _require(not stat.S_ISLNK(est.st_mode) and stat.S_ISDIR(est.st_mode), f"Invalid .git/objects entry: {entry!r}")
        if entry in ("info", "pack"):
            continue
        _require(_HEX2_RE.fullmatch(entry) is not None, f"Unexpected directory in .git/objects: {entry!r}")
        for obj_name in sorted(os.listdir(full)):
            ost = os.lstat(full / obj_name)
            _require(
                not stat.S_ISLNK(ost.st_mode) and stat.S_ISREG(ost.st_mode) and _HEX38_RE.fullmatch(obj_name) is not None,
                f"Invalid loose object in .git/objects/{entry}: {obj_name!r}",
            )

    refs_dir = git_dir / "refs"
    for entry in sorted(os.listdir(refs_dir)):
        est = os.lstat(refs_dir / entry)
        _require(not stat.S_ISLNK(est.st_mode) and stat.S_ISDIR(est.st_mode), f"Invalid .git/refs entry: {entry!r}")
        _require(entry in ("heads", "tags", "remotes", "notes", "replace", "stash"), f"Unexpected .git/refs dir: {entry!r}")

    def _raise_git_walk_error(err: OSError) -> None:
        raise ValueError(f"Unreadable .git subtree: {err}") from err

    for dp, dns, fns in os.walk(os.fspath(git_dir), topdown=True, onerror=_raise_git_walk_error, followlinks=False):
        for dn in dns:
            dst = os.lstat(os.path.join(dp, dn))
            _require(not stat.S_ISLNK(dst.st_mode), f"Symlink directory rejected inside .git: {dn}")
            _require(not dn.lower().endswith(".lean"), f"Surplus .lean directory rejected inside .git: {dn}")
        for fn in fns:
            fst = os.lstat(os.path.join(dp, fn))
            _require(not stat.S_ISLNK(fst.st_mode) and stat.S_ISREG(fst.st_mode), f"Non-regular file rejected inside .git: {fn}")
            _require(not fn.lower().endswith(".lean"), f"Surplus .lean file rejected inside .git: {fn}")
            _require(not fn.lower().endswith(".py"), f"Python file rejected inside .git: {fn}")


def load_repo_snapshot(repo_root: Path) -> RepoSnapshot:
    root, _, _ = resolve_safe_path(repo_root, allow_missing_tail=False)
    st_root = os.lstat(root)
    _require(not stat.S_ISLNK(st_root.st_mode) and stat.S_ISDIR(st_root.st_mode), f"Invalid repository root: {root}")

    bytes_cache: dict[str, bytes] = {}
    found_dirs: set[str] = {""}
    allowed_lean = {"lean/MHD2DCAP.lean", "lean/lakefile.lean"}

    def _raise_walk_error(err: OSError) -> None:
        raise ValueError(f"Unreadable repository subtree: {err}") from err

    for dirpath, dirnames, filenames in os.walk(os.fspath(root), topdown=True, onerror=_raise_walk_error, followlinks=False):
        dirnames.sort()
        filenames.sort()
        rel_dir = os.path.relpath(dirpath, os.fspath(root))
        rel_dir_posix = "" if rel_dir == "." else rel_dir.replace(os.sep, "/")

        if rel_dir_posix == "" and ".git" in dirnames:
            validate_git_dir(root / ".git")
            dirnames.remove(".git")

        if rel_dir_posix:
            found_dirs.add(rel_dir_posix)

        for dname in dirnames:
            full_d = os.path.join(dirpath, dname)
            rel_d = dname if not rel_dir_posix else f"{rel_dir_posix}/{dname}"
            st_d = os.lstat(full_d)
            _require(not stat.S_ISLNK(st_d.st_mode), f"Symlink directory rejected inside repository: {rel_d}")
            _require(not dname.lower().endswith(".lean"), f"Surplus .lean directory rejected: {rel_d}")

        for fname in filenames:
            full_f = os.path.join(dirpath, fname)
            rel_f = fname if not rel_dir_posix else f"{rel_dir_posix}/{fname}"
            st_f = os.lstat(full_f)
            _require(not stat.S_ISLNK(st_f.st_mode), f"Symlink file rejected inside repository: {rel_f}")
            if fname.lower().endswith(".lean"):
                _require(rel_f in allowed_lean, f"Surplus .lean file rejected: {rel_f}")
            _require(stat.S_ISREG(st_f.st_mode), f"Non-regular file rejected inside repository: {rel_f}")
            bytes_cache[rel_f] = read_regular_file_bytes(Path(full_f))

    return RepoSnapshot(
        repo_root=root,
        bytes_cache=bytes_cache,
        found_files=frozenset(bytes_cache),
        found_dirs=frozenset(found_dirs),
    )


def validate_sha256sums_bytes(
    manifest_raw: bytes,
    bytes_cache: dict[str, bytes],
    *,
    skip_disk_hash_for: frozenset[str] = frozenset(),
) -> dict[str, str]:
    text = decode_strict_utf8(manifest_raw, "SHA256SUMS", require_trailing_lf=True)
    lines = split_lf_lines(text, "SHA256SUMS")
    _require(
        len(lines) == len(EXPECTED_MANIFEST_FILES),
        f"SHA256SUMS entry count mismatch: got {len(lines)}, expected {len(EXPECTED_MANIFEST_FILES)}",
    )
    entries: dict[str, str] = {}
    ordered_paths: list[str] = []
    for idx, line in enumerate(lines, start=1):
        match = _SHA256_LINE_RE.fullmatch(line)
        _require(match is not None, f"Malformed SHA256SUMS line {idx}: {line!r}")
        digest, rel_path = match.group(1), match.group(2)
        _require(rel_path not in entries, f"Duplicate SHA256SUMS entry: {rel_path}")
        entries[rel_path] = digest
        ordered_paths.append(rel_path)

    _require(ordered_paths == sorted(ordered_paths), "SHA256SUMS entries are not in sorted order")
    _require(
        tuple(ordered_paths) == EXPECTED_MANIFEST_FILES,
        f"SHA256SUMS filename set mismatch: extra={sorted(set(ordered_paths) - set(EXPECTED_MANIFEST_FILES))} "
        f"missing={sorted(set(EXPECTED_MANIFEST_FILES) - set(ordered_paths))}",
    )

    # Always pin immutable entries in SHA256SUMS even if an output PNG is being regenerated.
    for rel_path, pinned_digest in IMMUTABLE_FILE_SHA256.items():
        _require(
            entries[rel_path] == pinned_digest,
            f"SHA256SUMS digest mismatch against pinned release digest for {rel_path}",
        )

    for rel_path, expected_digest in entries.items():
        if rel_path in skip_disk_hash_for:
            continue
        _require(rel_path in bytes_cache, f"Manifest file missing from repository snapshot: {rel_path}")
        actual_digest = hashlib.sha256(bytes_cache[rel_path]).hexdigest()
        _require(actual_digest == expected_digest, f"SHA-256 mismatch on disk for {rel_path}")

    return entries


def validate_release_integrity(
    snapshot: RepoSnapshot,
    *,
    check_pil: bool = True,
) -> dict[str, Any]:
    """Validate immutable inventory, .zenodo.json, Lean sources, Python AST, PNGs, and SHA256SUMS."""
    _require(
        snapshot.found_dirs == EXPECTED_REPO_DIRS,
        f"Unexpected or missing repository directories: extra={sorted(snapshot.found_dirs - EXPECTED_REPO_DIRS)} "
        f"missing={sorted(EXPECTED_REPO_DIRS - snapshot.found_dirs)}",
    )
    _require(
        snapshot.found_files == EXPECTED_REPO_FILES,
        f"Unexpected or missing repository files: extra={sorted(snapshot.found_files - EXPECTED_REPO_FILES)} "
        f"missing={sorted(EXPECTED_REPO_FILES - snapshot.found_files)}",
    )

    zenodo = validate_zenodo_bytes(snapshot.get_bytes(".zenodo.json"))

    lean_toolchain = decode_strict_utf8(snapshot.get_bytes("lean/lean-toolchain"), "lean/lean-toolchain", require_trailing_lf=True)
    _require(lean_toolchain == "leanprover/lean4:v4.37.1\n", "Unexpected lean/lean-toolchain contents")
    lakefile = decode_strict_utf8(snapshot.get_bytes("lean/lakefile.lean"), "lean/lakefile.lean", require_trailing_lf=True)
    _require("package mhd2dcap" in lakefile and "lean_lib MHD2DCAP" in lakefile, "Unexpected lean/lakefile.lean contents")
    lean_text = decode_strict_utf8(snapshot.get_bytes("lean/MHD2DCAP.lean"), "lean/MHD2DCAP.lean", require_trailing_lf=True)
    validate_lean_source_text(lean_text, "lean/MHD2DCAP.lean")

    for rel_path in sorted(EXPECTED_REPO_FILES):
        raw = snapshot.get_bytes(rel_path)
        if rel_path in PNG_FILES:
            validate_png_bytes(raw, rel_path, check_pil=check_pil)
        else:
            req_lf = rel_path not in NO_TRAILING_LF_IMMUTABLE
            text = decode_strict_utf8(raw, rel_path, require_trailing_lf=req_lf)
            if rel_path in PYTHON_SCRIPTS:
                validate_python_ast_text(text, rel_path)

    manifest = validate_sha256sums_bytes(snapshot.get_bytes("SHA256SUMS"), snapshot.bytes_cache)

    for rel_path, pinned_digest in IMMUTABLE_FILE_SHA256.items():
        actual = hashlib.sha256(snapshot.get_bytes(rel_path)).hexdigest()
        _require(actual == pinned_digest, f"Pinned immutable release digest mismatch for {rel_path}")

    return {
        "zenodo_version": zenodo["version"],
        "manifest_entries": len(manifest),
        "immutable_pinned": len(IMMUTABLE_FILE_SHA256),
        "lean_theorems": len(EXPECTED_LEAN_THEOREMS),
    }


def check_exact_radii(raw_cert: bytes, label: str, result: dict[str, Any], is_disk: bool = False) -> None:
    q = {k: parse_strict_ascii_fraction(t, f"{label}:{k}") for k, t in result["exact_endpoints"].items()}
    _require(all(x.denominator & (x.denominator - 1) == 0 for x in q.values()), f"non-dyadic endpoint in {label}")
    req_lf = is_disk or (label not in NO_TRAILING_LF_IMMUTABLE)
    c = loads_strict_json(raw_cert, label, float_mode="decimal", require_trailing_lf=req_lf)
    r_val = c["radius" if is_disk else "r_0"]
    r = Fraction(r_val) if type(r_val) is Decimal else parse_strict_ascii_fraction(r_val, f"{label}:radius")
    z2 = q["Z2" if is_disk else "Z2_r0"]
    p = q["p" if is_disk else "p_r0"]
    k = q["Z0"] + q["Z1"] + z2 * r
    _require(min(q["Y0"], q["Z0"], z2) >= 0 and q["Z1"] > 0 and r > 0, f"sign failure in {label}")
    _require(k <= q["kappa"] < 1 and q["Y0"] + (k - 1) * r <= p < 0, f"radii poly failure in {label}")
    _require(q["Y0"] + k * r < r, f"contraction self-map failure in {label}")
    if is_disk:
        _require(min(q["re_lo"], q["f_lower"], q["g_lower"]) > 0, f"disk positivity failure in {label}")
    else:
        _require(min(q["Re_lambda_lower"], q["v_norm_lower"]) > 0, f"plane positivity failure in {label}")
        _require((q["Bu_norm_lower"] > 0) == c["require_magnetic"], f"magnetic flag mismatch in {label}")


def _verify_plane_one(name: str, raw: bytes) -> tuple[str, dict[str, Any], dict[str, Any]]:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    import plane_mhd_verifier as pmv
    import plane_profile_gate as ppg

    rel = f"certs/plane/{name}.json"
    req_lf = rel not in NO_TRAILING_LF_IMMUTABLE
    cert = loads_strict_json(raw, rel, float_mode="decimal", require_trailing_lf=req_lf)
    g = ppg.gate(cert)
    _require(g["theorem1"] is True, f"profile gate failed on {name}")
    res = pmv.verify_certificate_bytes(raw, rel, require_trailing_lf=req_lf)
    _require(
        res["verdict"] == "VERIFIED_PASS" and all(res["checks"].values()),
        f"plane verify failed on {name}: {res.get('reason')}",
    )
    check_exact_radii(raw, rel, res, is_disk=False)
    return name, res, g


def _verify_disk_one(name: str, raw: bytes) -> tuple[str, dict[str, Any], dict[str, Any], dict[str, Any]]:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    import disk_exact_residuals as der
    import disk_mhd_verifier as dmv
    import disk_radial_check as drc

    rel = f"certs/disk/{name}.json"
    cert = loads_strict_json(raw, rel, float_mode="float", require_trailing_lf=True)
    res = dmv.verify(cert)
    _require(
        res["verdict"] == "VERIFIED_PASS" and all(res["checks"].values()),
        f"disk verify failed on {name}: {res.get('reason')}",
    )
    check_exact_radii(raw, rel, res, is_disk=True)
    rad = drc.check_certificate(cert, res)
    exact_res = der.check_exact(cert, res)
    return name, res, rad, exact_res


def run_plane_controls(snapshot: RepoSnapshot) -> int:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    from flint import acb, arb, ctx
    import disk_mhd_verifier as dmv
    import plane_mhd_verifier as pmv

    base = loads_strict_json(
        snapshot.get_bytes("certs/plane/pc2_mhd_beta010.json"),
        "certs/plane/pc2_mhd_beta010.json",
        float_mode="decimal",
        require_trailing_lf=False,
    )
    pc1 = loads_strict_json(
        snapshot.get_bytes("certs/plane/pc1_euler_beta0.json"),
        "certs/plane/pc1_euler_beta0.json",
        float_mode="decimal",
        require_trailing_lf=False,
    )

    # Pre-validate baselines before running negative controls
    _require(pmv.verify_ideal_mhd_hg(deepcopy(base))["verdict"] == "VERIFIED_PASS", "plane baseline pc2 failed")
    _require(pmv.verify_ideal_mhd_hg(deepcopy(pc1))["verdict"] == "VERIFIED_PASS", "plane baseline pc1 failed")

    cases: list[tuple[str, dict[str, Any], Any]] = []

    c = deepcopy(base)
    for z in [c["c_bar"]] + [z for k in ("v_bar", "ell", "s_plus_bar", "s_minus_bar") for z in c[k]]:
        z["im"] = str(Decimal(z["im"]).copy_negate())
    cases.append(("conjugate_stable", c, ["strict_instability_Re_lambda_gt_0"]))

    c = deepcopy(base)
    c["s_plus_bar"][0] = {"re": "10", "im": "0"}
    cases.append(("bad_inverse", c, "Neumann series failed"))

    c = deepcopy(base)
    c["v_bar"][-1] = {"re": "1e-4", "im": "0"}
    cases.append(("corrupt_tail", c, ["p_r0_strictly_negative"]))

    c = deepcopy(base)
    for key in ("v_bar", "ell"):
        c[key] = c[key][:10]
    cases.append(("underresolved", c, ["Z0_plus_Z1_lt_1", "p_r0_strictly_negative", "kappa_lt_1"]))

    cases.append(("fake_magnetic", dict(deepcopy(pc1), require_magnetic=True), ["magnetic_component_nontrivial"]))
    cases.append(("simple_omega", dict(deepcopy(base), omega_poly=[1, 0, -1]), "Omega fails finite energy"))
    cases.append(("simple_B", dict(deepcopy(base), b_poly=[1, 0, -1]), "B fails finite energy"))
    cases.append(("constant_shift", dict(deepcopy(base), omega_poly=["1.5"] + deepcopy(base["omega_poly"][1:])), "Omega fails finite energy"))
    cases.append(("simple_T", dict(deepcopy(base), profile_basis="chebyshev_T", omega_poly=[[1, 2], 0, [-1, 2]]), "Omega fails finite energy"))
    cases.append(("tiny_nonzero", dict(deepcopy(base), b_poly=["1e-500", 0, 0]), "B fails finite energy"))
    cases.append(("NaN", dict(deepcopy(base), c_bar={"re": "NaN", "im": 1}), "finite decimal"))
    cases.append(("interval", dict(deepcopy(base), nu="1 +/- .01"), "finite decimal"))
    cases.append(("nonreal", dict(deepcopy(base), b_poly=[{"re": 1, "im": "1e-200"}]), "finite decimal"))
    cases.append(("zero_denominator", dict(deepcopy(base), nu=[1, 0]), "Fraction"))
    cases.append(("false_string", dict(deepcopy(base), require_magnetic="false"), "must be boolean"))
    for i, mval in enumerate([1, -2, True, 2.5, "2"]):
        cases.append((f"bad_mode_{i}", dict(deepcopy(base), m=mval), "integer >= 2"))
    for key in ("skip_tail", "claimed_Z1", "override_Z1"):
        cases.append((key, dict(deepcopy(base), **{key: True}), "Unexpected certificate key"))

    for name, cert, expected in cases:
        v = pmv.verify_ideal_mhd_hg(cert)
        _require(v["verdict"] == "REJECTED", f"plane control {name} was NOT rejected")
        failed = [k for k, ok in v.get("checks", {}).items() if not ok]
        if isinstance(expected, list):
            _require(failed == expected, f"plane control {name} failed checks {failed} != {expected}")
        else:
            _require(expected in v.get("reason", ""), f"plane control {name} reason {v.get('reason')} missing {expected}")

    ctx.dps = 65
    z = acb(arb(1e-5, 1e-4), 0)
    one = arb(1)
    _require(pmv.norm_nu([z], one) >= arb("0.00011").upper(), "zero-straddling upper norm failed")
    _require(pmv.lower_norm([z], one).is_zero(), "zero-straddling lower norm failed")
    _require(dmv.norm([z], one) >= arb("0.00011").upper(), "disk zero-straddling norm failed")
    return len(cases) + 1


def run_disk_controls(snapshot: RepoSnapshot) -> int:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    import disk_mhd_verifier as dmv

    c = loads_strict_json(
        snapshot.get_bytes("certs/disk/shear_stressfree.json"),
        "certs/disk/shear_stressfree.json",
        float_mode="float",
        require_trailing_lf=True,
    )
    t = loads_strict_json(
        snapshot.get_bytes("certs/disk/tear_stressfree.json"),
        "certs/disk/tear_stressfree.json",
        float_mode="float",
        require_trailing_lf=True,
    )
    # Pre-validate baselines before negative controls
    _require(dmv.checked(deepcopy(c))["verdict"] == "VERIFIED_PASS", "disk baseline shear_stressfree failed")
    _require(dmv.checked(deepcopy(t))["verdict"] == "VERIFIED_PASS", "disk baseline tear_stressfree failed")

    k = deepcopy(c)
    k["w"][-1] = ["1e-5", "0"]
    tests = [
        ("tail_override", dict(deepcopy(c), claimed_Z1="0"), ["input key"]),
        ("nan", dict(deepcopy(c), radius="NaN"), ["ASCII rational"]),
        ("float", dict(deepcopy(c), eta=0.001), ["rational string"]),
        ("bad_weight", dict(deepcopy(c), rho="0.99"), ["rho"]),
        ("zero_eta", dict(deepcopy(c), eta=0), ["positive parameters"]),
        ("bad_symmetry", dict(deepcopy(t), **{"lambda": [t["lambda"][0], "1e-50"]}), ["symmetry"]),
        ("undersized_ball", dict(deepcopy(c), radius="1e-50"), ["p_negative"]),
        ("corrupt_tail", k, ["p_negative"]),
        ("wrong_wall", dict(deepcopy(c), wall="noslip"), ["p_negative"]),
        ("truncation", dict(deepcopy(c), w=deepcopy(c["w"][:10]), y=deepcopy(c["y"][:10]), M=35), ["Z0_plus_Z1_lt_1", "kappa_lt_1"]),
        ("negative_growth", dict(deepcopy(c), **{"lambda": ["-0.2", c["lambda"][1]]}), ["growth_positive"]),
        ("zero_a", dict(deepcopy(c), y=[["0", "0"]] * len(c["y"])), ["a_nonzero"]),
        ("large_ball", dict(deepcopy(c), radius="0.1"), ["phi_nonzero", "a_nonzero", "kappa_lt_1"]),
    ]
    for name, cert, expect in tests:
        v = dmv.checked(cert)
        failed = [kk for kk, ok in v.get("checks", {}).items() if not ok]
        _require(
            v["verdict"] == "REJECTED" and all(e in failed or e in v.get("reason", "") for e in expect),
            f"disk control {name} unexpected result: {v}",
        )
    return len(tests)


def run_tearing_controls(snapshot: RepoSnapshot) -> int:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    import tearing_variational_cert as tvc

    data = loads_strict_json(
        snapshot.get_bytes("certs/tearing/tearing_certs.json"),
        "certs/tearing/tearing_certs.json",
        float_mode="reject",
        require_trailing_lf=False,
    )
    rec = deepcopy(data["certificates"][1])
    Aq = tvc.fmpq_poly([tvc.rat(s) for s in rec["A"]])
    Fq = tvc.fmpq_poly([tvc.rat(s) for s in rec["F"]])

    # Pre-validate baseline passes
    q_ok, _ = tvc.Q(Aq, Fq, tvc.rat(rec["nu"]), tvc.rat(rec["eta"]), tvc.rat(rec["lam"]))
    _require(tvc.certified(q_ok), "tearing baseline control failed")

    # Control 1: violate boundary condition F(1) != 0
    Fq_bad = tvc.fmpq_poly([tvc.rat("1")] + [tvc.rat(s) for s in rec["F"][1:]])
    raised = False
    try:
        tvc.Q(Aq, Fq_bad, tvc.rat(rec["nu"]), tvc.rat(rec["eta"]), tvc.rat(rec["lam"]))
    except ValueError:
        raised = True
    _require(raised, "tearing BC violation control not rejected")

    # Control 2: excessive growth rate lam = 0.5
    q_bad, _ = tvc.Q(Aq, Fq, tvc.rat(rec["nu"]), tvc.rat(rec["eta"]), tvc.rat("0.5"))
    _require(not tvc.certified(q_bad), "tearing excessive-lambda control not rejected")
    return 2


def run_hardening_selftests(snapshot: RepoSnapshot) -> int:
    """Self-test strict UTF-8, JSON, ORCID, .zenodo.json, Lean, SHA256SUMS, and tree guards."""
    count = 0

    def expect_reject(fn, label: str) -> None:
        nonlocal count
        try:
            fn()
        except ValueError:
            count += 1
            return
        raise ValueError(f"Hardening negative control did not reject: {label}")

    # Pre-validate clean baselines
    clean_zenodo = snapshot.get_bytes(".zenodo.json")
    clean_lean = decode_strict_utf8(snapshot.get_bytes("lean/MHD2DCAP.lean"), "lean/MHD2DCAP.lean")
    clean_sums = snapshot.get_bytes("SHA256SUMS")
    clean_png = snapshot.get_bytes("figures/fig1_howard_gupta_and_cap_summary.png")
    validate_zenodo_bytes(clean_zenodo)
    validate_lean_source_text(clean_lean)
    validate_sha256sums_bytes(clean_sums, snapshot.bytes_cache)
    validate_png_bytes(clean_png, "baseline_png", check_pil=True)

    # UTF-8 / control / line-ending rejections
    expect_reject(lambda: decode_strict_utf8(b"\xef\xbb\xbf{}\n", "bom"), "utf8_bom")
    expect_reject(lambda: decode_strict_utf8(b"{}\r\n", "crlf"), "crlf")
    expect_reject(lambda: decode_strict_utf8(b"{\x00}\n", "nul"), "nul_byte")
    expect_reject(lambda: decode_strict_utf8(b"{}\x0b\n", "vt"), "vertical_tab")
    expect_reject(lambda: decode_strict_utf8("{\"a\":\"\u2028\"}\n".encode("utf-8"), "ls"), "line_sep")
    expect_reject(lambda: decode_strict_utf8(b"{}", "no_lf", require_trailing_lf=True), "missing_trailing_lf")

    # Strict JSON parser rejections
    expect_reject(lambda: loads_strict_json(b'{"a":1,"a":2}\n', "dup"), "duplicate_key")
    expect_reject(lambda: loads_strict_json(b'{"a":NaN}\n', "nan"), "json_nan")
    expect_reject(lambda: loads_strict_json(b'{"a":Infinity}\n', "inf"), "json_inf")
    expect_reject(lambda: loads_strict_json(b'{"a":-0}\n', "neg0_int"), "neg_zero_int")
    expect_reject(lambda: loads_strict_json(b'{"a":-0.0}\n', "neg0_flt"), "neg_zero_float")
    expect_reject(lambda: loads_strict_json(b'{"a":1e500}\n', "ovf"), "float_overflow")
    expect_reject(lambda: loads_strict_json(b'{"a":1e-500}\n', "udf"), "float_underflow")
    expect_reject(lambda: loads_strict_json(b'{"a":"\\u0000"}\n', "esc_nul"), "escaped_nul")
    expect_reject(lambda: loads_strict_json(b'{"a":"\\ud800"}\n', "esc_sur"), "escaped_surrogate")

    # ORCID and .zenodo.json rejections
    expect_reject(lambda: validate_orcid("0009-0002-3379-4541"), "orcid_bad_checksum")
    expect_reject(lambda: validate_orcid("\u0660009-0002-3379-4540"), "orcid_non_ascii")
    bad_z = deepcopy(EXPECTED_ZENODO)
    bad_z["version"] = "v1.0.0"
    expect_reject(lambda: validate_zenodo_bytes((dumps_strict_json(bad_z, indent=2) + "\n").encode("utf-8")), "zenodo_wrong_ver")
    bad_z2 = deepcopy(EXPECTED_ZENODO)
    bad_z2["extra"] = "nope"
    expect_reject(lambda: validate_zenodo_bytes((dumps_strict_json(bad_z2, indent=2) + "\n").encode("utf-8")), "zenodo_extra_key")

    # Lean audit rejections
    expect_reject(lambda: validate_lean_source_text(clean_lean + "\ntheorem fake : True := by sorry\n"), "lean_sorry")
    expect_reject(lambda: validate_lean_source_text(clean_lean + "\naxiom badAx : False\n"), "lean_axiom")
    expect_reject(lambda: validate_lean_source_text(clean_lean + "\ndef x := by native_decide\n"), "lean_native_decide")
    expect_reject(lambda: validate_lean_source_text(clean_lean + '\ndef s := s!"bad"\n'), "lean_interp_str")
    expect_reject(lambda: validate_lean_source_text(clean_lean + "\ntheorem\n  multilineHack : True := trivial\n"), "lean_multiline_thm")

    # PNG rejections
    expect_reject(lambda: validate_png_bytes(clean_png + b"extra", "trailing"), "png_trailing_bytes")
    bad_crc = bytearray(clean_png)
    bad_crc[16] ^= 0xFF
    expect_reject(lambda: validate_png_bytes(bytes(bad_crc), "bad_crc"), "png_bad_crc")

    # Tampered SHA256SUMS + locally refreshed digest on immutable README.md
    tampered_cache = dict(snapshot.bytes_cache)
    tampered_readme = tampered_cache["README.md"] + b"\n"
    tampered_cache["README.md"] = tampered_readme
    new_digest = hashlib.sha256(tampered_readme).hexdigest()
    old_digest = IMMUTABLE_FILE_SHA256["README.md"]
    tampered_sums = clean_sums.decode("utf-8").replace(old_digest, new_digest).encode("utf-8")
    expect_reject(lambda: validate_sha256sums_bytes(tampered_sums, tampered_cache), "pinned_readme_tamper")

    # Tree scan rejections (symlink, surplus .lean inside .git, unreadable subtree)
    with tempfile.TemporaryDirectory(prefix="mhd_guard_selftest_") as td:
        root = Path(td)
        (root / "a.txt").write_bytes(b"ok\n")
        (root / "link.txt").symlink_to(root / "a.txt")
        expect_reject(lambda: load_repo_snapshot(root), "repo_symlink")
        (root / "link.txt").unlink()

        git_dir = root / ".git"
        git_dir.mkdir()
        (git_dir / "HEAD").write_bytes(b"ref: refs/heads/main\n")
        (git_dir / "config").write_bytes(b"[core]\n\trepositoryformatversion = 0\n")
        (git_dir / "objects").mkdir()
        (git_dir / "refs").mkdir()
        (git_dir / "hidden.LEAN").write_bytes(b"theorem x : True := by sorry\n")
        expect_reject(lambda: load_repo_snapshot(root), "surplus_lean_in_git")
        (git_dir / "hidden.LEAN").unlink()
        (git_dir / "HEAD").write_bytes(b"ref: refs/heads/main.\n")
        expect_reject(lambda: load_repo_snapshot(root), "trailing_dot_git_ref")
        (git_dir / "HEAD").write_bytes(b"ref: refs/heads/main\n")
        import shutil
        shutil.rmtree(git_dir)

        unreadable = root / "locked"
        unreadable.mkdir()
        os.chmod(unreadable, 0o000)
        try:
            if os.geteuid() != 0:
                expect_reject(lambda: load_repo_snapshot(root), "unreadable_subtree")
        finally:
            os.chmod(unreadable, 0o700)

    # Verify subprocess flag propagation (-B and -O/-OO)
    proc = subprocess.run(
        python_cmd("-c", "import sys; print(sys.flags.dont_write_bytecode, sys.flags.optimize)"),
        capture_output=True,
        text=True,
        check=True,
    )
    parts = proc.stdout.strip().split()
    _require(
        len(parts) == 2 and parts[0] == "1" and int(parts[1]) == sys.flags.optimize,
        f"Subprocess flag propagation failed: got {proc.stdout!r}",
    )
    count += 1

    return count


def _parse_cli(argv: list[str]) -> tuple[Path, bool]:
    repo_root = REPO_ROOT
    selftest = False
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--selftest":
            selftest = True
            i += 1
        elif arg == "--repo-root":
            _require(i + 1 < len(argv), "--repo-root requires a path")
            repo_root = Path(argv[i + 1])
            i += 2
        else:
            raise ValueError(f"Unknown argument: {arg}")
    return repo_root, selftest


def main(argv: list[str] | None = None) -> int:
    if str(VERIFIERS_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFIERS_DIR))
    sys.modules.setdefault("verify_all", sys.modules[__name__])

    args = sys.argv[1:] if argv is None else argv
    repo_root, selftest_only = _parse_cli(args)

    # Single-read snapshot binds parsed bytes to hashed bytes (no mid-run TOCTOU)
    snapshot = load_repo_snapshot(repo_root)

    if selftest_only:
        import plane_profile_gate as ppg
        import tearing_variational_cert as tvc

        n_hard = run_hardening_selftests(snapshot)
        n_plane = run_plane_controls(snapshot)
        n_disk = run_disk_controls(snapshot)
        n_tear = run_tearing_controls(snapshot)
        _require(ppg.selftest() == 0, "plane_profile_gate selftest failed")
        tvc.self_audit()
        integrity = validate_release_integrity(snapshot)
        print(
            f"SELFTEST PASS: {n_hard} hardening + {n_plane} plane + {n_disk} disk + {n_tear} tearing controls; "
            f"manifest={integrity['manifest_entries']} pinned={integrity['immutable_pinned']}",
            flush=True,
        )
        return 0

    import disk_tail_audit as dta
    import plane_profile_gate as ppg
    import tearing_variational_cert as tvc

    workers = min(4, os.cpu_count() or 2)
    print("=== 1. Verifying 14 Theorem 1 Whole-Plane Certificates (12 distinct eigenpairs) ===", flush=True)
    plane_results: dict[str, Any] = {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(_verify_plane_one, name, snapshot.get_bytes(f"certs/plane/{name}.json"))
            for name in PLANE_ORDER
        ]
        for fut in as_completed(futs):
            name, res, g = fut.result()
            plane_results[name] = dict(
                verdict=res["verdict"],
                N=res["N"],
                nu=res["nu"],
                dps=res["dps"],
                bounds=res["bounds"],
                exact_endpoints=res["exact_endpoints"],
                profile_gate=g,
            )
            print(
                f"  [PASS] {name:16s} kappa={res['bounds']['kappa'][:10]} Re(lam)>={res['bounds']['Re_lambda_lower'][:12]}",
                flush=True,
            )

    print("\n=== 2. Verifying 4 Theorem 3b Finite-Dissipation Disk Certificates ===", flush=True)
    disk_results: dict[str, Any] = {}
    disk_exact_results: dict[str, Any] = {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(_verify_disk_one, name, snapshot.get_bytes(f"certs/disk/{name}.json"))
            for name in DISK_ORDER
        ]
        for fut in as_completed(futs):
            name, res, rad, exact_res = fut.result()
            disk_results[name] = dict(
                verdict=res["verdict"],
                N=res["N"],
                M=res["M"],
                dps=res["dps"],
                pure_real_symmetry=res["pure_real_symmetry"],
                bounds=res["bounds"],
                exact_endpoints=res["exact_endpoints"],
                radial_check=rad,
            )
            disk_exact_results[name] = exact_res
            extra = f" |a*(r_s)|>{rad['reversal_a_abs_lower_approx'][:12]}" if "reversal_a_abs_lower_approx" in rad else ""
            print(
                f"  [PASS] {name:18s} kappa={res['bounds']['kappa'][:10]} Re(lam)>={res['bounds']['re_lo'][:14]}{extra}",
                flush=True,
            )

    print("\n=== 3. Verifying 9 Theorem 3a Variational Tearing Trial Pairs ===", flush=True)
    tvc.self_audit()
    tearing_doc = loads_strict_json(
        snapshot.get_bytes("certs/tearing/tearing_certs.json"),
        "certs/tearing/tearing_certs.json",
        float_mode="reject",
        require_trailing_lf=False,
    )
    recs = tvc.validate_tearing_doc(tearing_doc)
    tearing_ok = sum(1 for r in recs if tvc.report(r))
    _require(tearing_ok == 9 and len(recs) == 9, f"tearing certs failed: {tearing_ok}/{len(recs)}")

    print("\n=== 4. Verifying Disk Inverse Tail Bounds (m = 2, 3 through degree 500) ===", flush=True)
    for m_val in (2, 3):
        audit_res = dta.verify_mode(m_val)
        _require(audit_res["violations"] == 0, f"disk tail audit failed for m={m_val}")
        print(f"  [PASS] disk_tail_audit m={m_val} identities={audit_res['identities']} violations=0", flush=True)

    print("\n=== 5. Cross-Checking Shipped Summary & Exact Disk Polynomials (Read-Only) ===", flush=True)
    shipped_summary = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/verified_summary.json"),
        "certs/reference_data/verified_summary.json",
        float_mode="reject",
        require_trailing_lf=True,
    )
    _require(set(shipped_summary) == {"counts", "plane", "disk"}, "verified_summary.json schema mismatch")
    _require(shipped_summary["plane"] == {k: plane_results[k] for k in PLANE_ORDER}, "plane summary mismatch")
    _require(shipped_summary["disk"] == {k: disk_results[k] for k in DISK_ORDER}, "disk summary mismatch")
    _require(
        shipped_summary["counts"]
        == {
            "plane_certificates": 14,
            "plane_distinct_eigenpairs": 12,
            "plane_magnetized_distinct": 11,
            "disk_certificates": 4,
            "tearing_trial_pairs": 9,
            "hostile_controls_rejected": 39,
        },
        "verified_summary.json counts mismatch",
    )

    shipped_poly = loads_strict_json(
        snapshot.get_bytes("certs/reference_data/disk_exact_polynomials.json"),
        "certs/reference_data/disk_exact_polynomials.json",
        float_mode="reject",
        require_trailing_lf=True,
    )
    for name in DISK_ORDER:
        _require(name in shipped_poly, f"missing {name} in disk_exact_polynomials.json")
        for field, val in disk_exact_results[name].items():
            _require(shipped_poly[name].get(field) == val, f"disk_exact_polynomials mismatch on {name}.{field}")
    print("  [PASS] Shipped verified_summary.json and disk_exact_polynomials.json match exactly.", flush=True)

    print("\n=== 6. Running Hostile Negative Controls & Self-Tests ===", flush=True)
    n_plane_ctrl = run_plane_controls(snapshot)
    n_disk_ctrl = run_disk_controls(snapshot)
    n_tear_ctrl = run_tearing_controls(snapshot)
    n_hard_ctrl = run_hardening_selftests(snapshot)
    _require(ppg.selftest() == 0, "plane_profile_gate selftest failed")
    _require(n_plane_ctrl + n_disk_ctrl + n_tear_ctrl == 39, "core control count mismatch")
    print(
        f"  [PASS] Hostile controls rejected: {n_plane_ctrl} plane + {n_disk_ctrl} disk + "
        f"{n_tear_ctrl} tearing + {n_hard_ctrl} integrity + profile gate selftest",
        flush=True,
    )

    print("\n=== 7. Release Inventory, Metadata, Lean, PNG, and SHA256SUMS Audit ===", flush=True)
    integrity = validate_release_integrity(snapshot)
    print(
        f"  [PASS] Release integrity verified: version={integrity['zenodo_version']} "
        f"manifest={integrity['manifest_entries']} pinned={integrity['immutable_pinned']} "
        f"lean_theorems={integrity['lean_theorems']}",
        flush=True,
    )

    print("\nALL CHECKS PASSED.", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
