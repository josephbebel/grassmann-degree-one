import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Bruen--Drudge counterexample on `J₃(4, 2)`

This file gives a small, executable model of the counterexample described in the
paper.  We work with vectors rather than quotienting by nonzero scalar multiples.
If `u, v` are linearly independent over `𝔽₃`, the four projective points on their
span are represented by

`u`, `v`, `u + v`, and `u - v`.

The exhaustive proofs below therefore check every projective line, without making
the implementation depend on a particular choice of normalized representatives.
-/

namespace GrassmannDegreeOne.Counterexample

open scoped BigOperators

/-- The field with three elements. -/
abbrev F3 := ZMod 3

/-- The ambient four-dimensional vector space over `𝔽₃`. -/
abbrev Vec := Fin 4 → F3

/-- Two vectors form a projective-line basis. -/
def Independent (u v : Vec) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ ∀ a : F3, v ≠ a • u

instance (u v : Vec) : Decidable (Independent u v) := by
  unfold Independent
  infer_instance

/-- The elliptic quadratic form `x² + y² + z² - w²`. -/
def quad (v : Vec) : F3 :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2

/-- The symmetric polar cross term of `quad`. -/
def cross (u v : Vec) : F3 :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

/-- The coefficient as a function of the value of the quadratic form. -/
def coefficientOfQuad (q : F3) : ℚ :=
  if q = 0 then 1 / 2
  else if q = 1 then 1 / 6
  else -1 / 6

/-- The coefficient attached to a projective point, as a rational number. -/
def coefficient (v : Vec) : ℚ :=
  coefficientOfQuad (quad v)

theorem quad_add (u v : Vec) :
    quad (u + v) = quad u + quad v + 2 * cross u v := by
  simp only [quad, cross, Pi.add_apply]
  ring

theorem quad_sub (u v : Vec) :
    quad (u - v) = quad u + quad v - 2 * cross u v := by
  simp only [quad, cross, Pi.sub_apply]
  ring

theorem quad_smul (a : F3) (v : Vec) : quad (a • v) = a ^ 2 * quad v := by
  simp only [quad, Pi.smul_apply, smul_eq_mul]
  ring

private theorem sq_eq_one_of_ne : ∀ a : F3, a ≠ 0 → a ^ 2 = 1 := by
  decide +kernel

private theorem f3_three_eq_zero : (3 : F3) = 0 := by
  decide +kernel

private theorem f3_two_eq_neg_one : (2 : F3) = -1 := by
  decide +kernel

private theorem f3_eq_one_or_neg_one_of_ne :
    ∀ a : F3, a ≠ 0 → a = 1 ∨ a = -1 := by
  decide +kernel

/-- The coefficient depends only on the projective point represented by `v`. -/
theorem coefficient_smul :
    ∀ (a : F3) (v : Vec), a ≠ 0 → coefficient (a • v) = coefficient v := by
  intro a v ha
  simp [coefficient, quad_smul, sq_eq_one_of_ne a ha]

/-- The value of the counterexample on the line spanned by `u` and `v`.

For independent `u, v`, the arguments of `coefficient` represent precisely the
four projective points of the line.
-/
def value (u v : Vec) : ℚ :=
  coefficient u + coefficient v + coefficient (u + v) + coefficient (u - v)

/-- The line value expressed using only the three polar invariants. -/
def invariantValue (a b d : F3) : ℚ :=
  coefficientOfQuad a + coefficientOfQuad b +
    coefficientOfQuad (a + b + 2 * d) + coefficientOfQuad (a + b - 2 * d)

theorem value_eq_invariantValue (u v : Vec) :
    value u v = invariantValue (quad u) (quad v) (cross u v) := by
  simp [value, coefficient, invariantValue, quad_add, quad_sub]

/-- The only `27`-row finite table needed for Booleanity.  The all-zero row is
excluded because an elliptic quadric contains no projective line. -/
private theorem invariantValue_isBoolean :
    ∀ a b d : F3, a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 →
      invariantValue a b d = 0 ∨ invariantValue a b d = 1 := by
  decide +kernel

private theorem two_squares_eq_zero :
    ∀ a b : F3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

/-- The possible supports of an isotropic vector.  This is an `81`-row table
over four field elements, independent of the ambient vector enumeration. -/
private theorem isotropic_support :
    ∀ x y z w : F3, x ^ 2 + y ^ 2 + z ^ 2 - w ^ 2 = 0 →
      (w = 0 ∧ ((x = 0 ∧ y = 0 ∧ z = 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0))) ∨
      (w ≠ 0 ∧ ((x ≠ 0 ∧ y = 0 ∧ z = 0) ∨
        (x = 0 ∧ y ≠ 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z ≠ 0))) := by
  decide +kernel

/-- The tangent plane at an isotropic point at infinity meets the quadric only
in that point. -/
private theorem tangent_at_infinity {sx sy sz x y z w : F3}
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (hsz : sz ^ 2 = 1)
    (hpolar : sx * x + sy * y + sz * z = 0)
    (hisotropic : x ^ 2 + y ^ 2 + z ^ 2 - w ^ 2 = 0) :
    ∃ a, x = a * sx ∧ y = a * sy ∧ z = a * sz ∧ w = 0 := by
  let X := sx * x
  let Y := sy * y
  let Z := sz * z
  have hsum : X + Y + Z = 0 := hpolar
  have hquad : X ^ 2 + Y ^ 2 + Z ^ 2 - w ^ 2 = 0 := by
    dsimp [X, Y, Z]
    calc
      (sx * x) ^ 2 + (sy * y) ^ 2 + (sz * z) ^ 2 - w ^ 2 =
          sx ^ 2 * x ^ 2 + sy ^ 2 * y ^ 2 + sz ^ 2 * z ^ 2 - w ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 + z ^ 2 - w ^ 2 := by rw [hsx, hsy, hsz]; ring
      _ = 0 := hisotropic
  have hZ : Z = -(X + Y) := by
    exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hsum)
  have hsquares : (X - Y) ^ 2 + w ^ 2 = 0 := by
    rw [hZ] at hquad
    linear_combination -hquad + (X ^ 2 + Y ^ 2) * f3_three_eq_zero
  rcases two_squares_eq_zero (X - Y) w hsquares with ⟨hXY, hw⟩
  have hXY' : X = Y := sub_eq_zero.mp hXY
  have hZX : Z = X := by
    rw [hZ, hXY']
    calc
      -(Y + Y) = -(2 * Y) := by ring
      _ = -((-1) * Y) := by rw [f3_two_eq_neg_one]
      _ = Y := by ring
  refine ⟨X, ?_, ?_, ?_, hw⟩
  · dsimp [X]
    calc
      x = sx ^ 2 * x := by rw [hsx]; simp
      _ = (sx * x) * sx := by ring
  · dsimp [X, Y] at hXY'
    calc
      y = sy ^ 2 * y := by rw [hsy]; simp
      _ = (sy * y) * sy := by ring
      _ = (sx * x) * sy := by rw [← hXY']
  · dsimp [X, Z] at hZX
    calc
      z = sz ^ 2 * z := by rw [hsz]; simp
      _ = (sz * z) * sz := by ring
      _ = (sx * x) * sz := by rw [hZX]

/-- Two independent vectors cannot span a totally singular line for this
elliptic form.  The proof uses the support classification above and elementary
tangent-plane algebra, rather than enumerating pairs of vectors. -/
private theorem independent_invariants_ne_zero :
    ∀ u v : Vec, Independent u v →
      quad u ≠ 0 ∨ quad v ≠ 0 ∨ cross u v ≠ 0 := by
  intro u v h
  by_contra hall
  simp only [not_or, not_ne_iff] at hall
  rcases hall with ⟨huq, hvq, huv⟩
  have ushape := isotropic_support (u 0) (u 1) (u 2) (u 3) (by simpa [quad] using huq)
  rcases ushape with ⟨hu3, hu0⟩ | ⟨hu3, hu0⟩
  · rcases hu0 with ⟨hu0, hu1, hu2⟩ | ⟨hu0, hu1, hu2⟩
    · apply h.1
      funext i
      fin_cases i <;> simp [hu0, hu1, hu2, hu3]
    · have hs0 := sq_eq_one_of_ne (u 0) hu0
      have hs1 := sq_eq_one_of_ne (u 1) hu1
      have hs2 := sq_eq_one_of_ne (u 2) hu2
      have hpolar : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
        simpa [cross, hu3] using huv
      rcases tangent_at_infinity hs0 hs1 hs2 hpolar (by simpa [quad] using hvq) with
        ⟨a, hv0, hv1, hv2, hv3⟩
      apply h.2.2 a
      funext i
      fin_cases i <;> simp [hv0, hv1, hv2, hv3, hu3, mul_comm]
  · rcases hu0 with hcase | hcase | hcase
    · rcases hcase with ⟨hu0, hu1, hu2⟩
      have hs0 := sq_eq_one_of_ne (u 0) hu0
      have hs3 := sq_eq_one_of_ne (u 3) hu3
      have hrel : u 0 * v 0 = u 3 * v 3 := by
        simpa [cross, hu1, hu2, sub_eq_zero] using huv
      let a := u 3 * v 3
      have hv0 : v 0 = a * u 0 := by
        dsimp [a]
        calc
          v 0 = u 0 ^ 2 * v 0 := by rw [hs0]; simp
          _ = u 0 * (u 0 * v 0) := by ring
          _ = u 0 * (u 3 * v 3) := by rw [hrel]
          _ = (u 3 * v 3) * u 0 := by ring
      have hv3 : v 3 = a * u 3 := by
        dsimp [a]
        calc
          v 3 = u 3 ^ 2 * v 3 := by rw [hs3]; simp
          _ = (u 3 * v 3) * u 3 := by ring
      have hscaled : (a * u 0) ^ 2 = (a * u 3) ^ 2 := by
        calc
          (a * u 0) ^ 2 = a ^ 2 * u 0 ^ 2 := by ring
          _ = a ^ 2 := by rw [hs0]; ring
          _ = a ^ 2 * u 3 ^ 2 := by rw [hs3]; ring
          _ = (a * u 3) ^ 2 := by ring
      have hrest : v 1 ^ 2 + v 2 ^ 2 = 0 := by
        calc
          v 1 ^ 2 + v 2 ^ 2 =
              (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2) - (v 0 ^ 2 - v 3 ^ 2) := by ring
          _ = 0 := by rw [show v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 = 0 by simpa [quad] using hvq,
            hv0, hv3, hscaled]; ring
      rcases two_squares_eq_zero _ _ hrest with ⟨hv1, hv2⟩
      apply h.2.2 a
      funext i
      fin_cases i <;> simp [hv0, hv1, hv2, hv3, hu1, hu2]
    · rcases hcase with ⟨hu0, hu1, hu2⟩
      have hs1 := sq_eq_one_of_ne (u 1) hu1
      have hs3 := sq_eq_one_of_ne (u 3) hu3
      have hrel : u 1 * v 1 = u 3 * v 3 := by
        simpa [cross, hu0, hu2, sub_eq_zero] using huv
      let a := u 3 * v 3
      have hv1 : v 1 = a * u 1 := by
        dsimp [a]
        calc
          v 1 = u 1 ^ 2 * v 1 := by rw [hs1]; simp
          _ = u 1 * (u 1 * v 1) := by ring
          _ = u 1 * (u 3 * v 3) := by rw [hrel]
          _ = (u 3 * v 3) * u 1 := by ring
      have hv3 : v 3 = a * u 3 := by
        dsimp [a]
        calc
          v 3 = u 3 ^ 2 * v 3 := by rw [hs3]; simp
          _ = (u 3 * v 3) * u 3 := by ring
      have hscaled : (a * u 1) ^ 2 = (a * u 3) ^ 2 := by
        calc
          (a * u 1) ^ 2 = a ^ 2 * u 1 ^ 2 := by ring
          _ = a ^ 2 := by rw [hs1]; ring
          _ = a ^ 2 * u 3 ^ 2 := by rw [hs3]; ring
          _ = (a * u 3) ^ 2 := by ring
      have hrest : v 0 ^ 2 + v 2 ^ 2 = 0 := by
        calc
          v 0 ^ 2 + v 2 ^ 2 =
              (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2) - (v 1 ^ 2 - v 3 ^ 2) := by ring
          _ = 0 := by rw [show v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 = 0 by simpa [quad] using hvq,
            hv1, hv3, hscaled]; ring
      rcases two_squares_eq_zero _ _ hrest with ⟨hv0, hv2⟩
      apply h.2.2 a
      funext i
      fin_cases i <;> simp [hv0, hv1, hv2, hv3, hu0, hu2]
    · rcases hcase with ⟨hu0, hu1, hu2⟩
      have hs2 := sq_eq_one_of_ne (u 2) hu2
      have hs3 := sq_eq_one_of_ne (u 3) hu3
      have hrel : u 2 * v 2 = u 3 * v 3 := by
        simpa [cross, hu0, hu1, sub_eq_zero] using huv
      let a := u 3 * v 3
      have hv2 : v 2 = a * u 2 := by
        dsimp [a]
        calc
          v 2 = u 2 ^ 2 * v 2 := by rw [hs2]; simp
          _ = u 2 * (u 2 * v 2) := by ring
          _ = u 2 * (u 3 * v 3) := by rw [hrel]
          _ = (u 3 * v 3) * u 2 := by ring
      have hv3 : v 3 = a * u 3 := by
        dsimp [a]
        calc
          v 3 = u 3 ^ 2 * v 3 := by rw [hs3]; simp
          _ = (u 3 * v 3) * u 3 := by ring
      have hscaled : (a * u 2) ^ 2 = (a * u 3) ^ 2 := by
        calc
          (a * u 2) ^ 2 = a ^ 2 * u 2 ^ 2 := by ring
          _ = a ^ 2 := by rw [hs2]; ring
          _ = a ^ 2 * u 3 ^ 2 := by rw [hs3]; ring
          _ = (a * u 3) ^ 2 := by ring
      have hrest : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        calc
          v 0 ^ 2 + v 1 ^ 2 =
              (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2) - (v 2 ^ 2 - v 3 ^ 2) := by ring
          _ = 0 := by rw [show v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 = 0 by simpa [quad] using hvq,
            hv2, hv3, hscaled]; ring
      rcases two_squares_eq_zero _ _ hrest with ⟨hv0, hv1⟩
      apply h.2.2 a
      funext i
      fin_cases i <;> simp [hv0, hv1, hv2, hv3, hu0, hu1]

/-- The explicit coefficient function is Boolean on every line of `J₃(4, 2)`. -/
theorem value_isBoolean :
    ∀ u v : Vec, Independent u v → value u v = 0 ∨ value u v = 1 := by
  intro u v h
  rw [value_eq_invariantValue]
  exact invariantValue_isBoolean _ _ _ (independent_invariants_ne_zero u v h)

/-- Swapping a line basis does not change the value. -/
theorem value_swap : ∀ u v : Vec, value v u = value u v := by
  intro u v
  unfold value
  have hneg : v - u = -(u - v) := by abel
  rw [hneg, ← neg_one_smul F3 (u - v), coefficient_smul (-1) (u - v) (by norm_num)]
  rw [add_comm u v]
  ac_rfl

/-- The elementary basis change `(u, v) ↦ (u, u + v)` does not change the
counterexample on a genuine line. -/
theorem value_shear :
    ∀ u v : Vec, Independent u v → value u (u + v) = value u v := by
  intro u v _
  unfold value
  have h₁ : u + (u + v) = -(u - v) := by
    ext i
    change u i + (u i + v i) = -(u i - v i)
    linear_combination (u i) * f3_three_eq_zero
  have h₂ : u - (u + v) = -v := by abel
  rw [h₁, h₂, ← neg_one_smul F3 (u - v), ← neg_one_smul F3 v,
    coefficient_smul (-1) (u - v) (by norm_num), coefficient_smul (-1) v (by norm_num)]
  ac_rfl

/-- Rescaling the first member of a line basis does not change the value. -/
theorem value_smul_left :
    ∀ (a : F3) (u v : Vec), a ≠ 0 → Independent u v → value (a • u) v = value u v := by
  intro a u v ha _
  have ha' : a = 1 ∨ a = -1 := f3_eq_one_or_neg_one_of_ne a ha
  rcases ha' with rfl | rfl
  · simp
  · unfold value
    simp only [neg_one_smul]
    have h₁ : -u + v = -(u - v) := by abel
    have h₂ : -u - v = -(u + v) := by abel
    rw [h₁, h₂, ← neg_one_smul F3 u, ← neg_one_smul F3 (u - v),
      ← neg_one_smul F3 (u + v), coefficient_smul (-1) u (by norm_num),
      coefficient_smul (-1) (u - v) (by norm_num),
      coefficient_smul (-1) (u + v) (by norm_num)]
    ac_rfl

/-- The eight nonzero coefficient pairs over `𝔽₃` form four projective
classes.  This is the finite arithmetic fact behind the four-point description
of every projective line. -/
theorem f3_coefficient_pair_classes :
    ∀ a b : F3, a ≠ 0 ∨ b ≠ 0 →
      (∃ t, t ≠ 0 ∧ a = t ∧ b = 0) ∨
      (∃ t, t ≠ 0 ∧ a = 0 ∧ b = t) ∨
      (∃ t, t ≠ 0 ∧ a = t ∧ b = t) ∨
      (∃ t, t ≠ 0 ∧ a = t ∧ b = -t) := by
  decide +kernel

theorem Independent.left_ne {u v : Vec} (h : Independent u v) : u ≠ 0 := h.1

theorem Independent.right_ne {u v : Vec} (h : Independent u v) : v ≠ 0 := h.2.1

theorem Independent.add_ne {u v : Vec} (h : Independent u v) : u + v ≠ 0 := by
  intro huv
  apply h.2.2 (-1)
  rw [neg_smul, one_smul]
  exact eq_neg_of_add_eq_zero_right huv

theorem Independent.sub_ne {u v : Vec} (h : Independent u v) : u - v ≠ 0 := by
  intro huv
  apply h.2.2 1
  have huv' : u = v := sub_eq_zero.mp huv
  simpa using huv'.symm

/-- The executable independence predicate agrees with linear independence of
the corresponding two-vector family (listed in the order convenient for
`linearIndependent_fin2`). -/
theorem Independent.linearIndependent {u v : Vec} (h : Independent u v) :
    LinearIndependent F3 ![v, u] := by
  refine (linearIndependent_fin2 (K := F3) (f := ![v, u])).mpr ⟨?_, ?_⟩
  · change u ≠ 0
    exact h.1
  · intro a
    change a • u ≠ v
    exact (h.2.2 a).symm

/-! ## A finite, intrinsic check of nontriviality -/

/-- A vector representative belongs to the span of `u` and `v`. -/
def MemSpan (p u v : Vec) : Prop :=
  ∃ a b : F3, p = a • u + b • v

instance (p u v : Vec) : Decidable (MemSpan p u v) := by
  unfold MemSpan
  infer_instance

/-- The point coordinate `xₚ`, evaluated on a line basis. -/
def pointValue (p u v : Vec) : ℚ :=
  if MemSpan p u v then 1 else 0

/-- The standard dot product used for projective duality. -/
def dot (u v : Vec) : F3 :=
  ∑ i, u i * v i

/-- The dual coordinate `yᵣ`, evaluated on a line basis. -/
def dualValue (r u v : Vec) : ℚ :=
  if dot u r = 0 ∧ dot v r = 0 then 1 else 0

/-- Equality of two line functions, restricted to genuine projective lines. -/
def SameLineFunction (f g : Vec → Vec → ℚ) : Prop :=
  ∀ u v, Independent u v → f u v = g u v

instance (f g : Vec → Vec → ℚ) : Decidable (SameLineFunction f g) := by
  unfold SameLineFunction
  infer_instance

/-- The eight families of trivial Boolean degree-one functions, expressed in the
finite vector model.  The condition `dot p r ≠ 0` is `p ∉ rᗮ`.
-/
def IsTrivial (f : Vec → Vec → ℚ) : Prop :=
  SameLineFunction f (fun _ _ ↦ 0) ∨
  SameLineFunction f (fun _ _ ↦ 1) ∨
  (∃ p, p ≠ 0 ∧ SameLineFunction f (pointValue p)) ∨
  (∃ p, p ≠ 0 ∧ SameLineFunction f (fun u v ↦ 1 - pointValue p u v)) ∨
  (∃ r, r ≠ 0 ∧ SameLineFunction f (dualValue r)) ∨
  (∃ r, r ≠ 0 ∧ SameLineFunction f (fun u v ↦ 1 - dualValue r u v)) ∨
  (∃ p r, p ≠ 0 ∧ r ≠ 0 ∧ dot p r ≠ 0 ∧
    SameLineFunction f (fun u v ↦ pointValue p u v + dualValue r u v)) ∨
  (∃ p r, p ≠ 0 ∧ r ≠ 0 ∧ dot p r ≠ 0 ∧
    SameLineFunction f (fun u v ↦ 1 - pointValue p u v - dualValue r u v))

/-! Only six fixed lines are needed to distinguish the counterexample from all
trivial functions.  This is much smaller than comparing every candidate with all
`6240` ordered line bases. -/

private abbrev a₁ : Vec := ![0, 0, 0, 1]
private abbrev a₂ : Vec := ![0, 0, 1, 0]
private abbrev b₁ : Vec := ![0, 1, 0, 0]
private abbrev b₂ : Vec := ![1, 0, 0, 1]
private abbrev c₁ : Vec := ![0, 1, 0, 1]
private abbrev c₂ : Vec := ![1, 0, 1, 1]
private abbrev d₁ : Vec := ![0, 0, 0, 1]
private abbrev d₂ : Vec := ![0, 1, 1, 0]
private abbrev e₁ : Vec := ![0, 0, 1, 0]
private abbrev e₂ : Vec := ![1, 0, 0, 0]
private abbrev f₁ : Vec := ![0, 0, 1, 1]
private abbrev f₂ : Vec := ![1, 1, 0, 0]

private theorem six_witnesses_independent :
    Independent a₁ a₂ ∧ Independent b₁ b₂ ∧ Independent c₁ c₂ ∧
    Independent d₁ d₂ ∧ Independent e₁ e₂ ∧ Independent f₁ f₂ := by
  decide +kernel

private theorem value_a_eq_one : value a₁ a₂ = 1 := by
  decide +kernel
private theorem value_b_eq_one : value b₁ b₂ = 1 := by
  decide +kernel
private theorem value_c_eq_one : value c₁ c₂ = 1 := by
  decide +kernel
private theorem value_d_eq_zero : value d₁ d₂ = 0 := by
  decide +kernel
private theorem value_e_eq_zero : value e₁ e₂ = 0 := by
  decide +kernel
private theorem value_f_eq_zero : value f₁ f₂ = 0 := by
  decide +kernel

private def OrthogonalToLine (r u v : Vec) : Prop := dot u r = 0 ∧ dot v r = 0

private instance (r u v : Vec) : Decidable (OrthogonalToLine r u v) := by
  unfold OrthogonalToLine
  infer_instance

/-! Pairwise complementarity of the two triples of fixed witness lines.  Each
check ranges over one vector only and contains no rational arithmetic. -/
private theorem point_ab : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p a₁ a₂ ∧ MemSpan p b₁ b₂) := by
  decide +kernel
private theorem point_ac : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p a₁ a₂ ∧ MemSpan p c₁ c₂) := by
  decide +kernel
private theorem point_bc : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p b₁ b₂ ∧ MemSpan p c₁ c₂) := by
  decide +kernel
private theorem point_de : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p d₁ d₂ ∧ MemSpan p e₁ e₂) := by
  decide +kernel
private theorem point_df : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p d₁ d₂ ∧ MemSpan p f₁ f₂) := by
  decide +kernel
private theorem point_ef : ∀ p : Vec, p ≠ 0 → ¬(MemSpan p e₁ e₂ ∧ MemSpan p f₁ f₂) := by
  decide +kernel

private theorem dual_ab : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r a₁ a₂ ∧ OrthogonalToLine r b₁ b₂) := by decide +kernel
private theorem dual_ac : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r a₁ a₂ ∧ OrthogonalToLine r c₁ c₂) := by decide +kernel
private theorem dual_bc : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r b₁ b₂ ∧ OrthogonalToLine r c₁ c₂) := by decide +kernel
private theorem dual_de : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r d₁ d₂ ∧ OrthogonalToLine r e₁ e₂) := by decide +kernel
private theorem dual_df : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r d₁ d₂ ∧ OrthogonalToLine r f₁ f₂) := by decide +kernel
private theorem dual_ef : ∀ r : Vec, r ≠ 0 →
    ¬(OrthogonalToLine r e₁ e₂ ∧ OrthogonalToLine r f₁ f₂) := by decide +kernel

private theorem value_ne_zero : ¬SameLineFunction value (fun _ _ ↦ 0) := by
  intro hs
  have h := hs a₁ a₂ six_witnesses_independent.1
  rw [value_a_eq_one] at h
  norm_num at h

private theorem value_ne_one : ¬SameLineFunction value (fun _ _ ↦ 1) := by
  intro hs
  have h := hs d₁ d₂ six_witnesses_independent.2.2.2.1
  rw [value_d_eq_zero] at h
  norm_num at h

private theorem point_witnesses :
    ∀ p : Vec, p ≠ 0 →
      value a₁ a₂ ≠ pointValue p a₁ a₂ ∨ value b₁ b₂ ≠ pointValue p b₁ b₂ := by
  intro p hp
  by_cases ha : MemSpan p a₁ a₂
  · right
    have hb : ¬MemSpan p b₁ b₂ := fun hb ↦ point_ab p hp ⟨ha, hb⟩
    simp [value_b_eq_one, pointValue, hb]
  · left
    simp [value_a_eq_one, pointValue, ha]

private theorem one_sub_point_witnesses :
    ∀ p : Vec, p ≠ 0 →
      value d₁ d₂ ≠ 1 - pointValue p d₁ d₂ ∨
      value e₁ e₂ ≠ 1 - pointValue p e₁ e₂ := by
  intro p hp
  by_cases hd : MemSpan p d₁ d₂
  · right
    have he : ¬MemSpan p e₁ e₂ := fun he ↦ point_de p hp ⟨hd, he⟩
    simp [value_e_eq_zero, pointValue, he]
  · left
    simp [value_d_eq_zero, pointValue, hd]

private theorem dual_witnesses :
    ∀ r : Vec, r ≠ 0 →
      value a₁ a₂ ≠ dualValue r a₁ a₂ ∨ value b₁ b₂ ≠ dualValue r b₁ b₂ := by
  intro r hr
  by_cases ha : OrthogonalToLine r a₁ a₂
  · right
    have hb : ¬OrthogonalToLine r b₁ b₂ := fun hb ↦ dual_ab r hr ⟨ha, hb⟩
    have hb' : ¬(dot b₁ r = 0 ∧ dot b₂ r = 0) := by
      simpa [OrthogonalToLine] using hb
    simp [value_b_eq_one, dualValue, hb']
  · left
    have ha' : ¬(dot a₁ r = 0 ∧ dot a₂ r = 0) := by
      simpa [OrthogonalToLine] using ha
    simp [value_a_eq_one, dualValue, ha']

private theorem one_sub_dual_witnesses :
    ∀ r : Vec, r ≠ 0 →
      value d₁ d₂ ≠ 1 - dualValue r d₁ d₂ ∨
      value e₁ e₂ ≠ 1 - dualValue r e₁ e₂ := by
  intro r hr
  by_cases hd : OrthogonalToLine r d₁ d₂
  · right
    have he : ¬OrthogonalToLine r e₁ e₂ := fun he ↦ dual_de r hr ⟨hd, he⟩
    have he' : ¬(dot e₁ r = 0 ∧ dot e₂ r = 0) := by
      simpa [OrthogonalToLine] using he
    simp [value_e_eq_zero, dualValue, he']
  · left
    have hd' : ¬(dot d₁ r = 0 ∧ dot d₂ r = 0) := by
      simpa [OrthogonalToLine] using hd
    simp [value_d_eq_zero, dualValue, hd']

private theorem orth_of_one_eq_point_add_dual {p r u v : Vec}
    (hval : value u v = 1) (hp : ¬MemSpan p u v)
    (heq : value u v = pointValue p u v + dualValue r u v) :
    OrthogonalToLine r u v := by
  by_contra hortho
  have hnot : ¬(dot u r = 0 ∧ dot v r = 0) := by
    simpa [OrthogonalToLine] using hortho
  rw [hval] at heq
  simp [pointValue, hp, dualValue, hnot] at heq

private theorem orth_of_zero_eq_one_sub_point_sub_dual {p r u v : Vec}
    (hval : value u v = 0) (hp : ¬MemSpan p u v)
    (heq : value u v = 1 - pointValue p u v - dualValue r u v) :
    OrthogonalToLine r u v := by
  by_contra hortho
  have hnot : ¬(dot u r = 0 ∧ dot v r = 0) := by
    simpa [OrthogonalToLine] using hortho
  rw [hval] at heq
  simp [pointValue, hp, dualValue, hnot] at heq

private theorem point_add_dual_witnesses :
    ∀ p r : Vec, p ≠ 0 → r ≠ 0 → dot p r ≠ 0 →
      value a₁ a₂ ≠ pointValue p a₁ a₂ + dualValue r a₁ a₂ ∨
      value b₁ b₂ ≠ pointValue p b₁ b₂ + dualValue r b₁ b₂ ∨
      value c₁ c₂ ≠ pointValue p c₁ c₂ + dualValue r c₁ c₂ := by
  intro p r hp hr _hpr
  by_contra hall
  simp only [not_or, not_ne_iff] at hall
  rcases hall with ⟨haeq, hbeq, hceq⟩
  by_cases hpa : MemSpan p a₁ a₂
  · have hpb : ¬MemSpan p b₁ b₂ := fun hpb ↦ point_ab p hp ⟨hpa, hpb⟩
    have hpc : ¬MemSpan p c₁ c₂ := fun hpc ↦ point_ac p hp ⟨hpa, hpc⟩
    have hrb := orth_of_one_eq_point_add_dual value_b_eq_one hpb hbeq
    have hrc := orth_of_one_eq_point_add_dual value_c_eq_one hpc hceq
    exact dual_bc r hr ⟨hrb, hrc⟩
  · have hra := orth_of_one_eq_point_add_dual value_a_eq_one hpa haeq
    by_cases hpb : MemSpan p b₁ b₂
    · have hpc : ¬MemSpan p c₁ c₂ := fun hpc ↦ point_bc p hp ⟨hpb, hpc⟩
      have hrc := orth_of_one_eq_point_add_dual value_c_eq_one hpc hceq
      exact dual_ac r hr ⟨hra, hrc⟩
    · have hrb := orth_of_one_eq_point_add_dual value_b_eq_one hpb hbeq
      exact dual_ab r hr ⟨hra, hrb⟩

private theorem one_sub_point_sub_dual_witnesses :
    ∀ p r : Vec, p ≠ 0 → r ≠ 0 → dot p r ≠ 0 →
      value d₁ d₂ ≠ 1 - pointValue p d₁ d₂ - dualValue r d₁ d₂ ∨
      value e₁ e₂ ≠ 1 - pointValue p e₁ e₂ - dualValue r e₁ e₂ ∨
      value f₁ f₂ ≠ 1 - pointValue p f₁ f₂ - dualValue r f₁ f₂ := by
  intro p r hp hr _hpr
  by_contra hall
  simp only [not_or, not_ne_iff] at hall
  rcases hall with ⟨hdeq, heeq, hfeq⟩
  by_cases hpd : MemSpan p d₁ d₂
  · have hpe : ¬MemSpan p e₁ e₂ := fun hpe ↦ point_de p hp ⟨hpd, hpe⟩
    have hpf : ¬MemSpan p f₁ f₂ := fun hpf ↦ point_df p hp ⟨hpd, hpf⟩
    have hre := orth_of_zero_eq_one_sub_point_sub_dual value_e_eq_zero hpe heeq
    have hrf := orth_of_zero_eq_one_sub_point_sub_dual value_f_eq_zero hpf hfeq
    exact dual_ef r hr ⟨hre, hrf⟩
  · have hrd := orth_of_zero_eq_one_sub_point_sub_dual value_d_eq_zero hpd hdeq
    by_cases hpe : MemSpan p e₁ e₂
    · have hpf : ¬MemSpan p f₁ f₂ := fun hpf ↦ point_ef p hp ⟨hpe, hpf⟩
      have hrf := orth_of_zero_eq_one_sub_point_sub_dual value_f_eq_zero hpf hfeq
      exact dual_df r hr ⟨hrd, hrf⟩
    · have hre := orth_of_zero_eq_one_sub_point_sub_dual value_e_eq_zero hpe heeq
      exact dual_de r hr ⟨hrd, hre⟩

/-- The counterexample is not any of the eight trivial functions. -/
theorem value_not_trivial : ¬IsTrivial value := by
  intro h
  rcases h with h0 | h1 | hpoint | hpointc | hdual | hdualc | hsum | hsumc
  · exact value_ne_zero h0
  · exact value_ne_one h1
  · rcases hpoint with ⟨p, hp, hpoint⟩
    rcases point_witnesses p hp with hne | hne
    · exact hne (hpoint a₁ a₂ six_witnesses_independent.1)
    · exact hne (hpoint b₁ b₂ six_witnesses_independent.2.1)
  · rcases hpointc with ⟨p, hp, hpoint⟩
    rcases one_sub_point_witnesses p hp with hne | hne
    · exact hne (hpoint d₁ d₂ six_witnesses_independent.2.2.2.1)
    · exact hne (hpoint e₁ e₂ six_witnesses_independent.2.2.2.2.1)
  · rcases hdual with ⟨r, hr, hdual⟩
    rcases dual_witnesses r hr with hne | hne
    · exact hne (hdual a₁ a₂ six_witnesses_independent.1)
    · exact hne (hdual b₁ b₂ six_witnesses_independent.2.1)
  · rcases hdualc with ⟨r, hr, hdual⟩
    rcases one_sub_dual_witnesses r hr with hne | hne
    · exact hne (hdual d₁ d₂ six_witnesses_independent.2.2.2.1)
    · exact hne (hdual e₁ e₂ six_witnesses_independent.2.2.2.2.1)
  · rcases hsum with ⟨p, r, hp, hr, hpr, hsum⟩
    rcases point_add_dual_witnesses p r hp hr hpr with hne | hne | hne
    · exact hne (hsum a₁ a₂ six_witnesses_independent.1)
    · exact hne (hsum b₁ b₂ six_witnesses_independent.2.1)
    · exact hne (hsum c₁ c₂ six_witnesses_independent.2.2.1)
  · rcases hsumc with ⟨p, r, hp, hr, hpr, hsum⟩
    rcases one_sub_point_sub_dual_witnesses p r hp hr hpr with hne | hne | hne
    · exact hne (hsum d₁ d₂ six_witnesses_independent.2.2.2.1)
    · exact hne (hsum e₁ e₂ six_witnesses_independent.2.2.2.2.1)
    · exact hne (hsum f₁ f₂ six_witnesses_independent.2.2.2.2.2)


end GrassmannDegreeOne.Counterexample
