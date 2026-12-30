#!/usr/bin/env python3
"""Independent fmpq verification of every disk inverse column G(T_n) and tail bound through degree 500."""
import sys
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_mhd_verifier import G, unit, tail, ctx, arb, require
from flint import fmpq as Q

ctx.dps = 80


def deriv(a):
    v = [Q(0)] * (len(a) + 1)
    for j in range(len(a) - 2, -1, -1):
        v[j] = 2 * (j + 1) * a[j + 1] + v[j + 2]
    v[0] /= 2
    return v[:-1]


def verify_mode(m):
    rows = []
    b = m + 1
    weights = [Q(1), Q(11, 10), Q(3, 2)]
    powers = [[r**k for k in range(502)] for r in weights]
    for n in range(501):
        p = [Q(0)] * (n + 2)
        p[n] = Q(1, 8 * (n + b))
        s = 2 * n * p[n]
        for k in range(n - 1, -1, -1):
            p[k] = -s / ((b + k) * (1 if k else 2))
            s += 2 * k * p[k]
        a = [Q(0)] * (n + 2)
        for j in range(1, n + 2):
            a[j] = ((2 if j == 1 else 1) * p[j - 1] - (p[j + 1] if j <= n else 0)) / (2 * j)
        a[0] = -sum(a)
        require(deriv(a) == p, "integration")
        z = deriv(p)
        image = [8 * (b * t + u) for t, u in zip(p, z)]
        for k, v in enumerate(z):
            if v:
                image[k + 1] += 4 * v
                image[abs(k - 1)] += 4 * v
        require(sum(a) == 0 and image == [Q(0)] * n + [Q(1), Q(0)], "inverse identity")
        require(
            all(
                z.imag == 0 and abs(z.real.mid().fmpq() - x) <= z.real.rad().fmpq()
                for z, x in zip(G(unit(n), m), a)
            ),
            "Acb inclusion",
        )
        if n < b + 1:
            continue
        C = Q(1, 4 * prod(n * n - i * i for i in range(1, b + 1)))
        for j in range(1, n - 1):
            exact = (2 * b - 1) * C * prod(range(j - b + 2, j + b - 1))
            require(abs(a[j]) == exact, "cancellation formula")
        require(
            sum(abs(z) for z in a[1 : n - 1])
            == Q((2 * b - 1) * n, 4 * (2 * b - 2) * (n + b - 2) * (n + b - 1) * (n + b)),
            "finite sum",
        )
        row = []
        for r, w in zip(weights, powers):
            value = sum(abs(z) * t for z, t in zip(a, w)) / w[n]
            bound = 2 * (r / 16 + Q(1, 8) + Q(n, 16 * (n - 1)) + Q(2 * b - 1, 4 * (2 * b - 2))) / (n * n)
            require(value <= bound and tail(n, m, arb(r)).fmpq() >= bound, "tail upper")
            row.append(value / bound)
        rows.append(row)
    return dict(
        m=m,
        identities=501,
        first=b + 1,
        last=500,
        checked_weights=list(map(str, weights)),
        max_ratio=[str(arb(max(col))) for col in zip(*rows)],
        violations=0,
    )


if __name__ == "__main__":
    results = [verify_mode(m) for m in (2, 3)]
    for res in results:
        print(res)
