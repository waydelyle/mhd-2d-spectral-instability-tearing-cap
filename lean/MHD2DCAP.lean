import Std

/- Kernel-checked algebra for the plane and disk certificates.
   Keep positive and negative terms separate, then normalize by associativity
   and commutativity. No external libraries or classical decision procedures. -/
namespace MHD2DCAP

private def diff (a b : Int) := a - b

private theorem dAdd (a b c d : Int) :
    diff a b + diff c d = diff (a+c) (b+d) := by
  simp only [diff, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc,
    Int.add_left_comm]

private theorem dSub (a b c d : Int) :
    diff a b - diff c d = diff (a+d) (b+c) := by
  simp only [diff, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem dMul (a b c d : Int) :
    diff a b * diff c d = diff (a*c+b*d) (a*d+b*c) := by
  simp only [diff, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem dEq {a b c d : Int} (h : a+d = c+b) : diff a b = diff c d := by
  unfold diff
  apply Int.sub_eq_iff_eq_add.mpr
  rw [Int.add_comm (c-d), ← Int.add_sub_assoc]
  exact (Int.sub_eq_iff_eq_add.mpr ((Int.add_comm b c).trans h.symm)).symm

private theorem asDiff (x : Int) : x = diff x 0 := (Int.sub_zero x).symm

private theorem square (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ, Int.pow_one]

-- Horner coefficients are integer expressions reduced by the kernel.
private def H (x a b : Int) := a + x*b
private def C (a : Int) := a

private theorem hornerX (x : Int) : x = H x (C 0) (C 1) := by
  rw [H, C, C, Int.mul_one, Int.zero_add]

private theorem addHH (x a b c d : Int) :
    H x a b + H x c d = H x (a+c) (b+d) := by
  simp only [H, Int.mul_add, Int.add_assoc, Int.add_left_comm]

private theorem addHC (x a b c : Int) :
    H x a b + C c = H x (a+C c) b := by
  exact Int.add_right_comm a (x*b) (C c)

private theorem addCH (x a b c : Int) :
    C c + H x a b = H x (C c+a) b := (Int.add_assoc _ _ _).symm

private theorem negH (x a b : Int) : -H x a b = H x (-a) (-b) := by
  rw [H, H, Int.neg_add, Int.mul_neg]

private theorem mulHC (x a b c : Int) :
    H x a b * C c = H x (a*C c) (b*C c) := by
  rw [H, H, Int.add_mul, Int.mul_assoc]

private theorem mulCH (x a b c : Int) :
    C c * H x a b = H x (a*C c) (b*C c) := by
  rw [Int.mul_comm, mulHC]

private theorem mulHH (x a b c d : Int) :
    H x a b * H x c d = H x (a*c) (b*c + H x a b*d) := by
  unfold H
  rw [Int.mul_add (a+x*b), Int.add_mul a (x*b) c, Int.mul_assoc x b c,
      Int.mul_left_comm (a+x*b) x d, Int.mul_add x, Int.add_assoc]

private theorem addCC (a b : Int) : C a + C b = C (a+b) := rfl
private theorem mulCC (a b : Int) : C a * C b = C (a*b) := rfl
private theorem negC (a : Int) : -C a = C (-a) := rfl

theorem fourthGap (j : Int) :
    (j-2)*(j-1)^2*(j+2)*(j+3) - (j-3)*j^2*(j+1)^2 =
      2*j^2*(j-1)^2 + 20*j - 12 := by
  simp only [square, Int.sub_eq_add_neg]
  rw [show (1:Int) = C 1 from rfl, show (2:Int) = C 2 from rfl,
      show (3:Int) = C 3 from rfl, show (12:Int) = C 12 from rfl,
      show (20:Int) = C 20 from rfl, hornerX j]
  simp only [mulHH, mulCH, mulHC, mulCC, addHH, addCH, addHC, addCC, negH, negC]
  change H j (-12) (H j 20 (H j 2 (H j (-4) (H j 2 0)))) = H j (-12) (H j 20 (H j 2 (H j (-4) 2)))
  rw [show H j 2 0 = 2 by rw [H, Int.mul_zero, Int.add_zero]]

#print axioms fourthGap

theorem diskCancellation (j b : Int) :
    (j + b)*(j + b - 1) - (j - b)*(j - b + 1) = 2*(2*b - 1)*j := by
  rw [asDiff j, asDiff b, asDiff 1, asDiff 2]
  simp only [dAdd, dSub, dMul, Int.mul_zero, Int.zero_mul, Int.add_zero,
    Int.zero_add, Int.mul_one]
  apply dEq
  have two : (2:Int) = 1+1 := rfl
  simp only [two, Int.mul_add, Int.mul_one,
    Int.mul_comm, Int.add_assoc, Int.add_left_comm, Int.add_comm]

#print axioms diskCancellation

theorem fourthStrict (j : Int) (hj : 1 ≤ j) :
    (j-3)*j^2*(j+1)^2 < (j-2)*(j-1)^2*(j+2)*(j+3) := by
  apply Int.lt_of_sub_pos
  rw [fourthGap, Int.add_sub_assoc]
  apply Int.add_pos_of_nonneg_of_pos
  · exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.sq_nonneg j))
      (Int.sq_nonneg (j-1))
  · apply Int.sub_pos_of_lt
    exact Int.lt_of_lt_of_le (show (12:Int) < 20*1 by decide)
      (Int.mul_le_mul_of_nonneg_left hj (by decide))

theorem fourthPower (j : Int) (hj : 1 ≤ j) :
    (j-3)*j^2*(j+1)^2 ≤ (j-2)*(j-1)^2*(j+2)*(j+3) :=
  Int.le_of_lt (fourthStrict j hj)

#print axioms fourthStrict
#print axioms fourthPower

/-- The sum starts at n-2 and descends by two, stopping before zero or at zero.
    The two components store the sums for n and n+1. -/
def parityPair (n : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (0,0)
    (fun k p => (p.2, p.1 + k*(k+1))) n

def paritySum (n : Nat) := (parityPair n).1

theorem parityStep (n : Nat) :
    paritySum (n+2) = paritySum n + n*(n+1) := rfl

private def budget (n : Nat) := 2*n^3 + 3*n^2

private theorem budgetStep (n : Nat) :
    budget n + 12*(n*(n+1)) ≤ budget (n+2) := by
  have h : budget (n+2) = budget n + 12*(n*(n+1)) + (24*n+28) := by
    unfold budget
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    have cube (a : Int) : a^3 = a*a*a := by rw [Int.pow_succ, square]
    simp only [cube, square]
    rw [show ((1:Nat):Int) = C 1 from rfl, show ((2:Nat):Int) = C 2 from rfl,
        show ((3:Nat):Int) = C 3 from rfl, show ((12:Nat):Int) = C 12 from rfl,
        show ((24:Nat):Int) = C 24 from rfl, show ((28:Nat):Int) = C 28 from rfl,
        hornerX (n:Int)]
    simp only [mulHH, mulCH, mulHC, mulCC, addHH, addCH, addHC, addCC]
    rfl
  rw [h]
  exact Nat.le_add_right _ _

theorem parityBoundAll (n : Nat) : 12 * paritySum n ≤ budget n := by
  suffices h : 12 * paritySum n ≤ budget n ∧
      12 * paritySum (n+1) ≤ budget (n+1) from h.1
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [parityStep, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_right ih.1 _) (budgetStep n)

theorem parityBound (n : Nat) (_hn : 2 ≤ n) :
    12 * paritySum n ≤ 2*n^3 + 3*n^2 := parityBoundAll n

#print axioms parityStep
#print axioms parityBoundAll
#print axioms parityBound

/-- Product of width consecutive naturals starting at a. -/
def consecutive (a width : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i p => p*(a+i)) width

theorem firstFactor (a w : Nat) :
    consecutive a (w+1) = a * consecutive (a+1) w := by
  induction w with
  | zero => exact (Nat.one_mul a).trans (Nat.mul_one a).symm
  | succ w ih =>
    change consecutive a (w+1) * (a+(w+1)) =
      a * (consecutive (a+1) w * (a+1+w))
    rw [ih, Nat.mul_assoc, Nat.add_assoc a 1 w, Nat.add_comm 1 w]

/-- Translating j=b-1+k turns j+2-b into k+1. There are t=n-b terms. -/
def windowSum (w t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => s + consecutive (k+1) w) t

theorem risingSum (w t : Nat) :
    (w+1)*windowSum w t = consecutive t (w+1) := by
  induction t with
  | zero =>
    rw [firstFactor, Nat.zero_mul]
    exact Nat.mul_zero _
  | succ t ih =>
    change (w+1)*(windowSum w t + consecutive (t+1) w) =
      consecutive (t+1) w * (t+1+w)
    rw [Nat.mul_add, ih, firstFactor, ← Nat.add_mul, Nat.mul_comm,
        Nat.add_assoc t 1 w, Nat.add_comm 1 w]

/-- Width 2*b-3 covers i=2-b,...,b-2, and the final product runs
    from n-b through (n-b)+(2*b-2)-1 = n+b-3 inclusive. -/
theorem diskTelescoping (b n : Nat) (hb : 2 ≤ b) (_hn : b+1 ≤ n) :
    (2*b-2) * windowSum (2*b-3) (n-b) = consecutive (n-b) (2*b-2) := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hb
  have h : 2*(2+k)-2 = 2*(2+k)-3+1 := by
    rw [Nat.mul_add, Nat.add_comm (2*2)]
    rfl
  rw [h]
  exact risingSum _ _

#print axioms firstFactor
#print axioms risingSum
#print axioms diskTelescoping

/-- Cleared form of the radial square completion. B2p stands for (B^2)'.
    For r nonzero, divide by r to get the square r*B^2*(phip-phi/r)^2
    and the product derivative (B^2*phi^2)'. -/
theorem magneticSquare (r B phi phip B2p : Int) :
    r^2*B^2*phip^2 + B^2*phi^2 + r*B2p*phi^2 =
      B^2*(r*phip-phi)^2 + r*(B2p*phi^2 + 2*B^2*phi*phip) := by
  simp only [square]
  rw [asDiff r, asDiff B, asDiff phi, asDiff phip, asDiff B2p, asDiff 2]
  simp only [dAdd, dSub, dMul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  apply dEq
  have two : (2:Int) = 1+1 := rfl
  simp only [two, Int.mul_add, Int.mul_one,
    Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
    Int.add_comm, Int.add_left_comm, Int.add_zero]

#print axioms magneticSquare

open Lean.Grind

private theorem subCancel {R : Type} [Ring R] (x y : R) : x-y+y=x := by
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]

/-- Algebraic self-map and contraction tests in any ordered commutative ring.
    The implication itself does not require signs on the coefficients. -/
theorem radiiPolynomial {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsPreorder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (Y0 Z0 Z1 Z2 r0 : R)
    (_hY : 0 ≤ Y0) (_h0 : 0 ≤ Z0) (_h1 : 0 ≤ Z1) (_h2 : 0 ≤ Z2)
    (_hr : 0 < r0) (hk : Z0 + Z1 + Z2*r0 < 1)
    (hp : Z2*r0^2 + Y0 < (1-Z0-Z1)*r0) :
    Y0 + (Z0 + Z1 + Z2*r0)*r0 < r0 ∧ Z0 + Z1 + Z2*r0 < 1 := by
  refine ⟨?_, hk⟩
  have h := (OrderedAdd.add_lt_left_iff ((Z0+Z1)*r0)).mp hp
  have cancel : (1-Z0-Z1)+(Z0+Z1) = 1 := by
    rw [Semiring.add_comm Z0 Z1, ← Semiring.add_assoc, subCancel, subCancel]
  rw [← Semiring.right_distrib (1-Z0-Z1), cancel, Semiring.one_mul,
      Semiring.add_comm (Z2*r0^2) Y0, Semiring.add_assoc,
      Semiring.add_comm (Z2*r0^2), Semiring.pow_succ, Semiring.pow_one,
      ← Semiring.mul_assoc, ← Semiring.right_distrib] at h
  exact h

#print axioms radiiPolynomial

private theorem addSwap {R : Type} [Semiring R] (a b c : R) :
    a+(b+c) = b+(a+c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

private theorem squarePlus {R : Type} [CommRing R] (x a : R) :
    x^2 + a^2 = (x-a)^2 + 2*a*x := by
  have expand (d : R) : (d+a)^2 + a^2 = d^2 + 2*a*(d+a) := by
    have two : (2:R) = 1+1 := Semiring.ofNat_succ 1
    simp only [Semiring.pow_succ, Semiring.pow_zero, two,
      Semiring.left_distrib,
      CommSemiring.mul_comm, Semiring.mul_one, Semiring.add_assoc, addSwap,
      Semiring.add_comm]
  have h := expand (x-a)
  rw [subCancel] at h
  exact h

/-- Pointwise radial identity in a field, prior to boundary integration. -/
theorem magneticField {R : Type} [Field R] (r B phi phip B2p : R) (hr : r ≠ 0) :
    r*B^2*phip^2 + B^2*phi^2/r + B2p*phi^2 =
      r*B^2*(phip-phi/r)^2 + (B2p*phi^2 + 2*B^2*phi*phip) := by
  have cancel : r*(phi/r) = phi := by
    rw [CommSemiring.mul_comm, Field.div_mul_cancel hr]
  have first : r*B^2*(phi/r)^2 = B^2*phi^2/r := by
    rw [Semiring.pow_succ (phi/r), Semiring.pow_one, ← Semiring.mul_assoc,
      CommSemiring.mul_comm r, Semiring.mul_assoc (B^2) r, cancel,
      Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.pow_succ phi,
      Semiring.pow_one, Semiring.mul_assoc, Semiring.mul_assoc, Semiring.mul_assoc]
  have second : r*B^2*(2*(phi/r)*phip) = 2*B^2*phi*phip := by
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm r, Semiring.mul_assoc (B^2) r,
        CommSemiring.mul_left_comm r, cancel, CommSemiring.mul_left_comm,
        ← Semiring.mul_assoc]
  have h := congrArg (fun x => r*B^2*x) (squarePlus phip (phi/r))
  rw [Semiring.left_distrib, Semiring.left_distrib, first, second] at h
  rw [h, Semiring.add_assoc, Semiring.add_comm (2*B^2*phi*phip)]

#print axioms magneticField
end MHD2DCAP
