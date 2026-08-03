import GrassmannDegreeOne.HyperplaneCoordinateCount
import GrassmannDegreeOne.GrassmannConnectivity
import GrassmannDegreeOne.GeneralPlaneQuantization

/-!
# The value on a coefficient-homogeneous reference subspace

Once projective Ramsey produces a subspace on which every point coefficient
is the same, Booleanity on any line in that subspace forces the common value
to be either zero or `1 / (q + 1)`.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- A coefficient function constant with value `d` on a subspace of dimension
at least two has `d = 0` or `d = 1/(q+1)`. -/
theorem homogeneousCoefficient_eq_zero_or_inv
    [FiniteDimensional K V] [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (W : Submodule K V) (hW : 2 ≤ Module.finrank K W) (d : ℝ)
    (hconstant : ∀ p : Point K V, p.submodule ≤ W → c p = d) :
    d = 0 ∨ d = 1 / ((Nat.card K : ℝ) + 1) := by
  classical
  obtain ⟨D, hD⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K W 2 hW
  let Y : Grassmannian K W 2 := ⟨D, hD⟩
  let X : Grassmannian K V 2 := Restriction.includeGrassmannian W Y
  have hXW : X.1 ≤ W := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.2
  have hsum :
      (∑ p : Point K V, c p * pointIndicator K V p X) =
        d * ((Nat.card K : ℝ) + 1) := by
    calc
      (∑ p : Point K V, c p * pointIndicator K V p X) =
          ∑ p : Point K V, d * pointIndicator K V p X := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : memSubspace K V p X.1
        · rw [hconstant p (hp.trans hXW)]
        · simp [pointIndicator, hp]
      _ = d * (∑ p : Point K V, pointIndicator K V p X) := by
        rw [Finset.mul_sum]
      _ = d * (projectivePointNumber K 2) := by
        rw [sum_pointIndicator K V 2 X]
      _ = d * ((Nat.card K : ℝ) + 1) := by
        norm_num [projectivePointNumber]
  have hvalue : f X = d * ((Nat.card K : ℝ) + 1) :=
    (hc X).trans hsum
  have hq1 : (Nat.card K : ℝ) + 1 ≠ 0 := by positivity
  rcases hbool X with hzero | hone
  · left
    rw [hzero] at hvalue
    exact (mul_eq_zero.mp hvalue.symm).resolve_right hq1
  · right
    apply (eq_div_iff hq1).2
    rw [hone] at hvalue
    exact hvalue.symm

end GrassmannDegreeOne.GeneralQ
