import GrassmannDegreeOne.GeneralPlaneQuantization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Isolating one coefficient on a projective line

This file records the exact local conclusion needed from the repeated
affine-Ramsey argument in the general-field proof.  After separating the
coefficient at a point `p` from the sum on a line through `p`, Booleanity says
that the coefficient is either the negative of the remaining sum or one
minus that sum.  Consequently, if the Ramsey/geometric argument can arrange
that remaining sum to be either `0` or `(q - 1) / q`, every coefficient lies
in the four-value palette

`0, 1, -(q - 1) / q, 1 / q`.

The last hypothesis is deliberately exposed as `HasIsolatingLine`.  Proving
it for every point is the residual affine-Ramsey step; the conversion from
that statement to global four-value membership is entirely formalized here.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- The contribution to a line sum from all points except `p`. -/
noncomputable def lineRemainder [Fintype (Point K V)]
    (c : Point K V → ℝ) (p : Point K V)
    (L : Grassmannian K V 2) : ℝ := by
  classical
  exact ∑ r : Point K V,
    if r = p then 0 else c r * pointIndicator K V r L

/-- A line through `p` isolates its coefficient if the contribution of all
other points is one of the two sums required by the four-value argument. -/
def HasIsolatingLine [Fintype (Point K V)]
    (c : Point K V → ℝ) (p : Point K V) : Prop :=
  ∃ L : Grassmannian K V 2,
    memSubspace K V p L.1 ∧
      (lineRemainder K V c p L = 0 ∨
        lineRemainder K V c p L =
          ((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ))

/-- Separating one incident point from its line gives the coefficient plus
the contribution of all remaining points. -/
theorem expansion_at_line_eq_coefficient_add_remainder
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hc : IsCoefficientExpansion K V f c)
    (p : Point K V) (L : Grassmannian K V 2)
    (hpL : memSubspace K V p L.1) :
    f L = c p + lineRemainder K V c p L := by
  classical
  rw [hc L]
  unfold lineRemainder
  calc
    (∑ r : Point K V, c r * pointIndicator K V r L) =
        ∑ r : Point K V,
          ((if r = p then c p else 0) +
            (if r = p then 0 else c r * pointIndicator K V r L)) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = p
      · subst r
        simp [pointIndicator, hpL]
      · simp [hr]
    _ = (∑ r : Point K V, if r = p then c p else 0) +
          ∑ r : Point K V,
            if r = p then 0 else c r * pointIndicator K V r L := by
      rw [Finset.sum_add_distrib]
    _ = c p + ∑ r : Point K V,
          if r = p then 0 else c r * pointIndicator K V r L := by
      simp

/-- Booleanity leaves only two possibilities for an isolated coefficient:
the negative of the remainder or one minus the remainder. -/
theorem coefficient_eq_neg_remainder_or_one_sub_remainder
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (p : Point K V) (L : Grassmannian K V 2)
    (hpL : memSubspace K V p L.1) :
    c p = -lineRemainder K V c p L ∨
      c p = 1 - lineRemainder K V c p L := by
  have hexp := expansion_at_line_eq_coefficient_add_remainder
    K V hc p L hpL
  rcases hbool L with hzero | hone
  · left
    linarith
  · right
    linarith

/-- An isolating line forces its distinguished coefficient into the standard
four-value palette. -/
theorem coefficient_mem_fourValues_of_hasIsolatingLine
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (p : Point K V) (hiso : HasIsolatingLine K V c p) :
    c p = 0 ∨ c p = 1 ∨
      c p = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
      c p = 1 / (Nat.card K : ℝ) := by
  rcases hiso with ⟨L, hpL, hrem⟩
  have hcoefficient := coefficient_eq_neg_remainder_or_one_sub_remainder
    K V hbool hc p L hpL
  rcases hrem with hzero | hstandard
  · rw [hzero] at hcoefficient
    rcases hcoefficient with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · rw [hstandard] at hcoefficient
    rcases hcoefficient with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · right
      right
      right
      have hqNat : 0 < Nat.card K := Nat.card_pos
      have hq : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast hqNat.ne'
      calc
        c p = 1 - (((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) := h
        _ = 1 / (Nat.card K : ℝ) := by
          field_simp [hq]
          ring

/-- Pointwise isolating lines imply global membership in the standard
four-value coefficient palette. -/
theorem all_coefficients_mem_fourValues_of_isolatingLines
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (hiso : ∀ p : Point K V, HasIsolatingLine K V c p) :
    ∀ p : Point K V,
      c p = 0 ∨ c p = 1 ∨
        c p = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
        c p = 1 / (Nat.card K : ℝ) := by
  intro p
  exact coefficient_mem_fourValues_of_hasIsolatingLine
    K V hbool hc p (hiso p)

end GrassmannDegreeOne.GeneralQ
