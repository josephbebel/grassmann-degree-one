import GrassmannDegreeOne.BinaryFanoChart
import Mathlib.Tactic.NormNum

/-!
# Transporting Fano-plane coefficients

This file proves the plane-local part of the coefficient argument.  A Boolean
function on the seven lines of an intrinsic plane has a unique degree-one
coefficient expansion.  After applying a `FanoChart`, its coefficients are the
rational numbers computed by `fanoCoefficient`; consequently every plane is
of type `C` or of type `D`.

Propagation of the type between intersecting planes, and the final count
excluding the global `D` alternative, are intentionally left to the ambient
`PG(3,2)` module.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

/-- The inverse incidence-matrix weight at point `p` and line `r`. -/
def fanoInverseWeight (p : FanoPoint) (r : FanoLine) : ℚ :=
  if fanoIncident p r then 1 / 3 else -(1 / 6)

/-- The explicit inverse of the Fano point-line incidence matrix. -/
private theorem fano_inverse_matrix : ∀ p q : FanoPoint,
    (∑ r : FanoLine, fanoInverseWeight p r *
      (if fanoIncident q r then (1 : ℚ) else 0)) =
        if p = q then 1 else 0 := by
  native_decide

/-- The closed formula in `BinaryFinite` is the weighted inverse-incidence
sum. -/
theorem fanoCoefficient_eq_weighted : ∀ (b : FanoLine → Bool) p,
    fanoCoefficient b p =
      ∑ r : FanoLine, fanoInverseWeight p r *
        (if b r then (1 : ℚ) else 0) := by
  native_decide

/-- Regard a Boolean line coloring as a real-valued function. -/
def realBooleanLineValue (b : FanoLine → Bool) (r : FanoLine) : ℝ :=
  if b r then 1 else 0

/-- A coefficient expansion in the point-line incidence basis of the
coordinate Fano plane. -/
def IsFanoCoefficientExpansion (b : FanoLine → Bool)
    (c : FanoPoint → ℝ) : Prop :=
  ∀ r, realBooleanLineValue b r =
    ∑ p : FanoPoint, if fanoIncident p r then c p else 0

/-- The Fano incidence functions form a basis: every coefficient in an
expansion is the rational coefficient given by `fanoCoefficient`. -/
theorem fanoCoefficient_unique {b : FanoLine → Bool} {c : FanoPoint → ℝ}
    (hexp : IsFanoCoefficientExpansion b c) (p : FanoPoint) :
    c p = (fanoCoefficient b p : ℝ) := by
  classical
  have hmatrix (q : FanoPoint) :
      (∑ r : FanoLine, (fanoInverseWeight p r : ℝ) *
        (if fanoIncident q r then (1 : ℝ) else 0)) =
          if p = q then 1 else 0 := by
    have h := congrArg (fun z : ℚ => (z : ℝ))
      (fano_inverse_matrix p q)
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_one,
      Rat.cast_zero] using h
  have hweighted :
      (∑ r : FanoLine, (fanoInverseWeight p r : ℝ) *
        realBooleanLineValue b r) = c p := by
    calc
      _ = ∑ r : FanoLine, (fanoInverseWeight p r : ℝ) *
          (∑ q : FanoPoint, if fanoIncident q r then c q else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hexp r]
      _ = ∑ r : FanoLine, ∑ q : FanoPoint,
          (fanoInverseWeight p r : ℝ) *
            (if fanoIncident q r then c q else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
      _ = ∑ q : FanoPoint, ∑ r : FanoLine,
          (fanoInverseWeight p r : ℝ) *
            (if fanoIncident q r then c q else 0) :=
        Finset.sum_comm
      _ = ∑ q : FanoPoint,
          (∑ r : FanoLine, (fanoInverseWeight p r : ℝ) *
            (if fanoIncident q r then (1 : ℝ) else 0)) * c q := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        cases hqr : fanoIncident q r <;> simp [hqr]
      _ = ∑ q : FanoPoint, (if p = q then 1 else 0) * c q := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hmatrix q]
      _ = c p := by simp
  have hformula :
      (fanoCoefficient b p : ℝ) =
        ∑ r : FanoLine, (fanoInverseWeight p r : ℝ) *
          realBooleanLineValue b r := by
    have h := congrArg (fun z : ℚ => (z : ℝ))
      (fanoCoefficient_eq_weighted b p)
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_one,
      Rat.cast_zero, realBooleanLineValue] using h
  exact hweighted.symm.trans hformula.symm

abbrev PlaneContainedPoint (A : Plane4) :=
  {p : Point4 // GrassmannDegreeOne.memSubspace FanoField V4 p A.1}

abbrev PlaneContainedLine (A : Plane4) :=
  {L : Line4 // L.1 ≤ A.1}

noncomputable local instance (A : Plane4) :
    Fintype (PlaneContainedPoint A) :=
  Fintype.ofFinite (PlaneContainedPoint A)

/-- A point-coefficient expansion of a function on the seven lines contained
in `A`. -/
def IsPlaneCoefficientExpansion (A : Plane4)
    (g : PlaneContainedLine A → ℝ) (c : PlaneContainedPoint A → ℝ) : Prop :=
  ∀ L, g L = ∑ p : PlaneContainedPoint A,
    if GrassmannDegreeOne.memSubspace FanoField V4 p.1 L.1.1 then c p else 0

/-- Encode a real Boolean function on the intrinsic lines using a Fano
chart. -/
noncomputable def encodePlaneBoolean {A : Plane4} (chart : FanoChart A)
    (g : PlaneContainedLine A → ℝ) : FanoLine → Bool :=
  fun r ↦ if g (chart.lineEquiv.symm r) = 1 then true else false

theorem realBooleanLineValue_encodePlaneBoolean {A : Plane4}
    (chart : FanoChart A) (g : PlaneContainedLine A → ℝ)
    (hg : ∀ L, g L = 0 ∨ g L = 1) (r : FanoLine) :
    realBooleanLineValue (encodePlaneBoolean chart g) r =
      g (chart.lineEquiv.symm r) := by
  rcases hg (chart.lineEquiv.symm r) with hzero | hone
  · simp [realBooleanLineValue, encodePlaneBoolean, hzero]
  · simp [realBooleanLineValue, encodePlaneBoolean, hone]

/-- Transport an intrinsic coefficient expansion through the point and line
parts of a Fano chart. -/
theorem transported_isFanoCoefficientExpansion {A : Plane4}
    (chart : FanoChart A) (g : PlaneContainedLine A → ℝ)
    (c : PlaneContainedPoint A → ℝ)
    (hg : ∀ L, g L = 0 ∨ g L = 1)
    (hexp : IsPlaneCoefficientExpansion A g c) :
    IsFanoCoefficientExpansion (encodePlaneBoolean chart g)
      (fun p ↦ c (chart.pointEquiv.symm p)) := by
  intro r
  let L := chart.lineEquiv.symm r
  rw [realBooleanLineValue_encodePlaneBoolean chart g hg r, hexp L]
  rw [← chart.pointEquiv.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  have hinc := chart.incidence (chart.pointEquiv.symm p) L
  have hline : chart.lineEquiv L = r := chart.lineEquiv.apply_symm_apply r
  rw [hline] at hinc
  have hinc' : GrassmannDegreeOne.memSubspace FanoField V4
      (chart.pointEquiv.symm p).1 L.1.1 ↔ fanoIncident p r = true := by
    simpa using hinc
  by_cases hpL : GrassmannDegreeOne.memSubspace FanoField V4
      (chart.pointEquiv.symm p).1 L.1.1
  · have : fanoIncident p r = true := hinc'.mp hpL
    simp [hpL, this]
  · have : fanoIncident p r = false :=
      Bool.eq_false_of_not_eq_true (fun h ↦ hpL (hinc'.mpr h))
    simp [hpL, this]

/-- Formula and uniqueness for coefficients on an arbitrary intrinsic
plane. -/
theorem planeCoefficient_eq_fanoCoefficient {A : Plane4}
    (chart : FanoChart A) (g : PlaneContainedLine A → ℝ)
    (c : PlaneContainedPoint A → ℝ)
    (hg : ∀ L, g L = 0 ∨ g L = 1)
    (hexp : IsPlaneCoefficientExpansion A g c)
    (p : PlaneContainedPoint A) :
    c p =
      (fanoCoefficient (encodePlaneBoolean chart g) (chart.pointEquiv p) : ℝ) := by
  let htransport := transported_isFanoCoefficientExpansion chart g c hg hexp
  simpa using fanoCoefficient_unique htransport (chart.pointEquiv p)

/-- Rational coefficients and their local `C`/`D` alternative on one plane. -/
structure PlaneRationalCoefficientData (A : Plane4)
    (g : PlaneContainedLine A → ℝ) (c : PlaneContainedPoint A → ℝ) where
  pointEquiv : PlaneContainedPoint A ≃ FanoPoint
  coefficient : PlaneContainedPoint A → ℚ
  coefficient_eq : ∀ p, c p = (coefficient p : ℝ)
  typeC_or_typeD :
    (∀ p, InC (coefficient p)) ∨
      ((∀ p, InD (coefficient p)) ∧
        (Finset.univ.filter fun q ↦
          coefficient (pointEquiv.symm q) == 1 / 6).card = 4)

/-- The local Fano certificate supplies rationality and gives every intrinsic
plane a uniform coefficient type. -/
noncomputable def planeRationalCoefficientData {A : Plane4}
    (chart : FanoChart A) (g : PlaneContainedLine A → ℝ)
    (c : PlaneContainedPoint A → ℝ)
    (hg : ∀ L, g L = 0 ∨ g L = 1)
    (hexp : IsPlaneCoefficientExpansion A g c) :
    PlaneRationalCoefficientData A g c where
  pointEquiv := chart.pointEquiv
  coefficient p :=
    fanoCoefficient (encodePlaneBoolean chart g) (chart.pointEquiv p)
  coefficient_eq p := planeCoefficient_eq_fanoCoefficient chart g c hg hexp p
  typeC_or_typeD := by
    let b := encodePlaneBoolean chart g
    rcases fano_coefficient_certificate b with hC | hD
    · left
      intro p
      exact hC (chart.pointEquiv p)
    · right
      refine ⟨fun p ↦ hD.1 (chart.pointEquiv p), ?_⟩
      simpa [b] using hD.2

/-- Plane-local output used by the later global propagation argument. -/
theorem every_plane_has_uniform_coefficient_type (A : Plane4)
    (g : PlaneContainedLine A → ℝ) (c : PlaneContainedPoint A → ℝ)
    (hg : ∀ L, g L = 0 ∨ g L = 1)
    (hexp : IsPlaneCoefficientExpansion A g c) :
    Nonempty (PlaneRationalCoefficientData A g c) := by
  let chart := Classical.choice (fanoChart_nonempty A)
  exact ⟨planeRationalCoefficientData chart g c hg hexp⟩

end GrassmannDegreeOne.Binary
