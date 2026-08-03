import GrassmannDegreeOne.BinaryCoefficientTransport
import GrassmannDegreeOne.BinaryPG4Chart
import GrassmannDegreeOne.GrassmannConnectivity

/-!
# Ambient propagation of binary coefficients

This file connects one global point-coefficient expansion on `Line4` to the
plane-local rational data constructed in `BinaryCoefficientTransport`.
It then isolates the overlap argument forcing intersecting planes to have the
same local coefficient type.

The final exclusion of the global `D` alternative is proved by counting
marked point-plane flags in the coordinate model of `PG(3,2)`.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

noncomputable local instance : Fintype Point4 := Fintype.ofFinite Point4

/-- A global coefficient expansion, in the indicator-normalized form most
convenient for restriction to a plane. -/
def IsGlobalCoefficientExpansion (f : Line4 → ℝ) (c : Point4 → ℝ) : Prop :=
  ∀ L, f L = ∑ p : Point4,
    if GrassmannDegreeOne.memSubspace FanoField V4 p L.1 then c p else 0

/-- The usual degree-one expansion can be put in indicator-normalized form. -/
theorem exists_globalCoefficientExpansion_of_hasDegreeOne
    (f : Line4 → ℝ)
    (hf : GrassmannDegreeOne.HasDegreeOne FanoField V4 f) :
    ∃ c : Point4 → ℝ, IsGlobalCoefficientExpansion f c := by
  classical
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, fun L => ?_⟩
  rw [hc L]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hpL : GrassmannDegreeOne.memSubspace FanoField V4 p L.1 <;>
    simp [GrassmannDegreeOne.pointIndicator, hpL]

/-- Restrict an ambient line function to the seven lines of `A`. -/
def restrictFunctionToPlane (A : Plane4) (f : Line4 → ℝ) :
    PlaneContainedLine A → ℝ :=
  fun L => f L.1

/-- Restrict ambient point coefficients to the seven points of `A`. -/
def restrictCoefficientToPlane (A : Plane4) (c : Point4 → ℝ) :
    PlaneContainedPoint A → ℝ :=
  fun p => c p.1

/-- Terms belonging to points outside `A` vanish on every line contained in
`A`; hence a global expansion restricts to the intrinsic plane expansion. -/
theorem globalCoefficientExpansion_restricts_to_plane
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hexp : IsGlobalCoefficientExpansion f c) (A : Plane4) :
    IsPlaneCoefficientExpansion A
      (restrictFunctionToPlane A f) (restrictCoefficientToPlane A c) := by
  classical
  intro L
  rw [restrictFunctionToPlane, hexp L.1]
  simp only [restrictCoefficientToPlane]
  let inside : Point4 → Prop := fun p =>
    GrassmannDegreeOne.memSubspace FanoField V4 p A.1
  let term : Point4 → ℝ := fun p =>
    if GrassmannDegreeOne.memSubspace FanoField V4 p L.1.1 then c p else 0
  rw [← Finset.sum_subtype
    (Finset.univ.filter inside) (by simp [inside]) term]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hpA : inside p
  · simp [inside, hpA, term]
  · have hpL : ¬GrassmannDegreeOne.memSubspace FanoField V4 p L.1.1 :=
      fun h => hpA (h.trans L.2)
    simp [inside, hpA, term, hpL]

/-- Booleanity also restricts pointwise to a plane. -/
theorem boolean_restricts_to_plane {f : Line4 → ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) (A : Plane4) :
    ∀ L, restrictFunctionToPlane A f L = 0 ∨
      restrictFunctionToPlane A f L = 1 :=
  fun L => hf L.1

/-- Canonical local rational data obtained from one ambient real expansion. -/
noncomputable def ambientPlaneCoefficientData
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) (A : Plane4) :
    PlaneRationalCoefficientData A
      (restrictFunctionToPlane A f) (restrictCoefficientToPlane A c) :=
  planeRationalCoefficientData (intrinsicFanoChart A)
    (restrictFunctionToPlane A f) (restrictCoefficientToPlane A c)
    (boolean_restricts_to_plane hbool A)
    (globalCoefficientExpansion_restricts_to_plane hexp A)

/-- The local rational coefficient casts to the original ambient real
coefficient. -/
theorem ambientPlaneCoefficientData_cast_eq
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) (A : Plane4)
    (p : PlaneContainedPoint A) :
    ((ambientPlaneCoefficientData hbool hexp A).coefficient p : ℝ) = c p.1 :=
  (ambientPlaneCoefficientData hbool hexp A).coefficient_eq p |>.symm

/-- The finite sets `C` and `D` of possible rational coefficients are
disjoint. -/
theorem not_inC_and_inD (x : ℚ) : ¬(InC x ∧ InD x) := by
  intro hx
  rcases hx with ⟨hC, hD⟩
  simp only [InC, InCPlus, InCMinus, InD, Bool.or_eq_true,
    beq_iff_eq] at hC hD
  rcases hD with (h | h) | h <;> norm_num [h] at hC

/-- The two local alternatives, used as the color on the plane-overlap
graph. -/
inductive PlaneCoefficientType where
  | C
  | D
  deriving DecidableEq

/-- Choose the `C` branch when available.  Since `C` and `D` are disjoint,
this choice is canonical for nonempty projective planes. -/
noncomputable def PlaneRationalCoefficientData.coefficientType
    {A : Plane4} {g : PlaneContainedLine A → ℝ}
    {c : PlaneContainedPoint A → ℝ}
    (data : PlaneRationalCoefficientData A g c) : PlaneCoefficientType :=
  if ∀ p, InC (data.coefficient p) then .C else .D

theorem PlaneRationalCoefficientData.coefficientType_eq_C_iff
    {A : Plane4} {g : PlaneContainedLine A → ℝ}
    {c : PlaneContainedPoint A → ℝ}
    (data : PlaneRationalCoefficientData A g c) :
    data.coefficientType = .C ↔ ∀ p, InC (data.coefficient p) := by
  classical
  simp [PlaneRationalCoefficientData.coefficientType]

theorem PlaneRationalCoefficientData.coefficientType_eq_D_iff
    {A : Plane4} {g : PlaneContainedLine A → ℝ}
    {c : PlaneContainedPoint A → ℝ}
    (data : PlaneRationalCoefficientData A g c) :
    data.coefficientType = .D ↔ ∀ p, InD (data.coefficient p) := by
  classical
  constructor
  · intro htype
    by_cases hC : ∀ p, InC (data.coefficient p)
    · unfold PlaneRationalCoefficientData.coefficientType at htype
      rw [if_pos hC] at htype
      cases htype
    · exact (data.typeC_or_typeD.resolve_left hC).1
  · intro hD
    have hnotC : ¬∀ p, InC (data.coefficient p) := by
      intro hC
      let p := data.pointEquiv.symm (0 : FanoPoint)
      exact not_inC_and_inD (data.coefficient p) ⟨hC p, hD p⟩
    unfold PlaneRationalCoefficientData.coefficientType
    rw [if_neg hnotC]

/-- Two planes overlap when they contain a common ambient projective point. -/
def PlanesOverlap (A B : Plane4) : Prop :=
  ∃ p : Point4,
    GrassmannDegreeOne.memSubspace FanoField V4 p A.1 ∧
      GrassmannDegreeOne.memSubspace FanoField V4 p B.1

/-- Any two projective planes in `PG(3,2)` overlap.  Intrinsically, their
three-dimensional vector subspaces have an intersection of positive
dimension because their sum has dimension at most four. -/
theorem planesOverlap (A B : Plane4) : PlanesOverlap A B := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
  have hsum : Module.finrank FanoField
        (A.1 ⊔ B.1 : Submodule FanoField V4) +
      Module.finrank FanoField
        (A.1 ⊓ B.1 : Submodule FanoField V4) = 6 := by
    simpa [A.2, B.2] using hdim
  have hsup :
      Module.finrank FanoField (A.1 ⊔ B.1 : Submodule FanoField V4) ≤
        Module.finrank FanoField V4 :=
    Submodule.finrank_le (A.1 ⊔ B.1)
  have hV : Module.finrank FanoField V4 = 4 :=
    Module.finrank_fin_fun FanoField
  have hinf : 0 < Module.finrank FanoField
      (A.1 ⊓ B.1 : Submodule FanoField V4) := by
    omega
  letI : Nontrivial (A.1 ⊓ B.1 : Submodule FanoField V4) :=
    Module.nontrivial_of_finrank_pos hinf
  obtain ⟨x, hx⟩ := exists_ne
    (0 : (A.1 ⊓ B.1 : Submodule FanoField V4))
  let p : Point4 := Projectivization.mk FanoField (x : V4)
    (Subtype.coe_injective.ne hx)
  refine ⟨p, ?_, ?_⟩
  · unfold GrassmannDegreeOne.memSubspace
    dsimp [p]
    rw [Submodule.span_singleton_le_iff_mem]
    exact (show A.1 ⊓ B.1 ≤ A.1 from inf_le_left) x.2
  · unfold GrassmannDegreeOne.memSubspace
    dsimp [p]
    rw [Submodule.span_singleton_le_iff_mem]
    exact (show A.1 ⊓ B.1 ≤ B.1 from inf_le_right) x.2

/-- On an overlap, the two local rationalizations assign exactly the same
rational number to the common ambient coefficient. -/
theorem ambientPlane_coefficients_agree_on_overlap
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c)
    {A B : Plane4} {p : Point4}
    (hpA : GrassmannDegreeOne.memSubspace FanoField V4 p A.1)
    (hpB : GrassmannDegreeOne.memSubspace FanoField V4 p B.1) :
    (ambientPlaneCoefficientData hbool hexp A).coefficient ⟨p, hpA⟩ =
      (ambientPlaneCoefficientData hbool hexp B).coefficient ⟨p, hpB⟩ := by
  apply Rat.cast_injective (α := ℝ)
  rw [ambientPlaneCoefficientData_cast_eq hbool hexp A ⟨p, hpA⟩,
    ambientPlaneCoefficientData_cast_eq hbool hexp B ⟨p, hpB⟩]

/-- Intersecting planes have the same local coefficient type. -/
theorem ambientPlane_coefficientType_eq_of_overlap
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c)
    {A B : Plane4} (hAB : PlanesOverlap A B) :
    (ambientPlaneCoefficientData hbool hexp A).coefficientType =
      (ambientPlaneCoefficientData hbool hexp B).coefficientType := by
  obtain ⟨p, hpA, hpB⟩ := hAB
  let dataA := ambientPlaneCoefficientData hbool hexp A
  let dataB := ambientPlaneCoefficientData hbool hexp B
  have heq : dataA.coefficient ⟨p, hpA⟩ =
      dataB.coefficient ⟨p, hpB⟩ :=
    ambientPlane_coefficients_agree_on_overlap hbool hexp hpA hpB
  by_contra htype
  cases hA : dataA.coefficientType <;>
    cases hB : dataB.coefficientType
  · exact htype (hA.trans hB.symm)
  · have hCA := dataA.coefficientType_eq_C_iff.mp hA
    have hDB := dataB.coefficientType_eq_D_iff.mp hB
    exact not_inC_and_inD (dataA.coefficient ⟨p, hpA⟩)
      ⟨hCA ⟨p, hpA⟩, heq ▸ hDB ⟨p, hpB⟩⟩
  · have hDA := dataA.coefficientType_eq_D_iff.mp hA
    have hCB := dataB.coefficientType_eq_C_iff.mp hB
    exact not_inC_and_inD (dataB.coefficient ⟨p, hpB⟩)
      ⟨hCB ⟨p, hpB⟩, heq.symm ▸ hDA ⟨p, hpA⟩⟩
  · exact htype (hA.trans hB.symm)

/-- Since every two intrinsic planes overlap, the local coefficient type is
uniform over all planes. -/
theorem ambientPlane_coefficientType_uniform
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) :
    ∃ t : PlaneCoefficientType, ∀ A : Plane4,
      (ambientPlaneCoefficientData hbool hexp A).coefficientType = t := by
  obtain ⟨U, hU⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional
      FanoField V4 3 (by
        rw [Module.finrank_fin_fun FanoField]
        norm_num)
  let A₀ : Plane4 := ⟨U, hU⟩
  refine ⟨(ambientPlaneCoefficientData hbool hexp A₀).coefficientType, fun A => ?_⟩
  exact ambientPlane_coefficientType_eq_of_overlap hbool hexp
    (planesOverlap A A₀)

/-- The global counting statement that the uniform local type cannot be `D`.
It is kept as a named interface for the final proposition. -/
def GlobalDCountingExclusion : Prop :=
  ∀ (f : Line4 → ℝ) (c : Point4 → ℝ)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c),
    ¬∀ A : Plane4,
      (ambientPlaneCoefficientData hbool hexp A).coefficientType = .D

/-- The global `D` alternative is impossible: its four marked coefficients
in each of the fifteen planes would give `60` marked point-plane flags,
whereas every marked point belongs to seven planes. -/
theorem globalDCountingExclusion : GlobalDCountingExclusion := by
  classical
  intro f c hbool hexp hallD
  let chart : PG4Chart := standardPG4Chart
  let marked : PG4Index → Bool := fun q ↦
    decide (c (chart.pointEquiv.symm q) = (1 / 6 : ℝ))
  apply pg4_no_four_in_every_plane
  refine ⟨marked, ?_⟩
  intro r
  let A : Plane4 := chart.planeEquiv.symm r
  let data := ambientPlaneCoefficientData hbool hexp A
  have hnotC : ¬∀ p, InC (data.coefficient p) := by
    intro hC
    have htypeC : data.coefficientType = .C :=
      data.coefficientType_eq_C_iff.mpr hC
    have htypeD : data.coefficientType = .D := hallD A
    rw [htypeC] at htypeD
    cases htypeD
  have hlocal := (data.typeC_or_typeD.resolve_left hnotC).2
  rw [Finset.card_filter] at hlocal ⊢
  rw [← chart.pointEquiv.sum_comp]
  calc
    (∑ p : Point4,
        if pg4Incident (chart.pointEquiv p) r &&
          marked (chart.pointEquiv p) then 1 else 0) =
        ∑ p : Point4,
          if GrassmannDegreeOne.memSubspace FanoField V4 p A.1 then
            (if c p = (1 / 6 : ℝ) then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      have hplane : chart.planeEquiv A = r :=
        chart.planeEquiv.apply_symm_apply r
      have hinc := chart.point_mem_plane p A
      rw [hplane] at hinc
      by_cases hpA : GrassmannDegreeOne.memSubspace FanoField V4 p A.1
      · have hpinc : pg4Incident (chart.pointEquiv p) r = true := hinc.mp hpA
        simp [marked, hpA, hpinc]
      · have hpinc : pg4Incident (chart.pointEquiv p) r = false :=
          Bool.eq_false_of_not_eq_true (fun h ↦ hpA (hinc.mpr h))
        simp [marked, hpA, hpinc]
    _ = ∑ p : PlaneContainedPoint A,
          if c p.1 = (1 / 6 : ℝ) then 1 else 0 := by
      let inside : Point4 → Prop := fun p =>
        GrassmannDegreeOne.memSubspace FanoField V4 p A.1
      let term : Point4 → ℕ := fun p =>
        if c p = (1 / 6 : ℝ) then 1 else 0
      calc
        (∑ p : Point4, if inside p then term p else 0) =
            ∑ p ∈ Finset.univ.filter inside, term p := by
          rw [← Finset.sum_filter]
        _ = ∑ p : PlaneContainedPoint A, term p.1 := by
          exact Finset.sum_subtype _ (by simp [inside]) term
    _ = ∑ p : PlaneContainedPoint A,
          if data.coefficient p == 1 / 6 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      have hcoeff : c p.1 = ((data.coefficient p : ℚ) : ℝ) :=
        data.coefficient_eq p
      have heq : c p.1 = (1 / 6 : ℝ) ↔
          data.coefficient p = (1 / 6 : ℚ) := by
        constructor
        · intro h
          apply Rat.cast_injective (α := ℝ)
          rw [← hcoeff, h]
          norm_num
        · intro h
          rw [hcoeff, h]
          norm_num
      simpa only [beq_iff_eq, heq]
    _ = ∑ q : FanoPoint,
          if data.coefficient (data.pointEquiv.symm q) == 1 / 6
          then 1 else 0 := by
      symm
      simpa using (data.pointEquiv.symm.sum_comp fun p =>
        if data.coefficient p == 1 / 6 then (1 : ℕ) else 0)
    _ = 4 := hlocal

end GrassmannDegreeOne.Binary
