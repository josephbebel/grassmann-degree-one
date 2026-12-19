import GrassmannDegreeOne.Restriction
import GrassmannDegreeOne.GrassmannConnectivity
import GrassmannDegreeOne.RestrictionPropagation

/-!
# Restriction tables for trivial forms

This file records the basis-free, one-step restriction rules.  A projective
covector on a subspace is represented abstractly by the equality of its
hyperplane indicator with the restricted ambient indicator; construction and
uniqueness of that representative can be supplied separately.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace RestrictionTable

/-- A trivial form `s` on `U` represents the restriction of the ambient form
`t`.  This pointwise formulation avoids function-extensionality bookkeeping. -/
def RestrictsTo (U : Submodule 𝔽 V) (k : ℕ)
    (t : TrivialForm 𝔽 V k) (s : TrivialForm 𝔽 U k) : Prop :=
  ∀ W : Grassmannian 𝔽 U k,
    TrivialForm.eval (𝔽 := 𝔽) (V := V) t
        (Restriction.includeGrassmannian U W) =
      TrivialForm.eval (𝔽 := 𝔽) (V := U) s W

/-- A local covector represents the restriction of an ambient covector when
their hyperplane indicators agree on every Grassmannian level. -/
def CovectorRestrictsTo (U : Submodule 𝔽 V) (k : ℕ)
    (r : Covector 𝔽 V) (s : Covector 𝔽 U) : Prop :=
  ∀ W : Grassmannian 𝔽 U k,
    hyperplaneIndicator 𝔽 V r (Restriction.includeGrassmannian U W) =
      hyperplaneIndicator 𝔽 U s W

/-- The coannihilator of the span of one functional is its ordinary kernel. -/
theorem mem_span_dualCoannihilator_iff
    {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    (φ : Module.Dual 𝔽 M) (x : M) :
    x ∈ (𝔽 ∙ φ).dualCoannihilator ↔ φ x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h
    exact h φ (Submodule.mem_span_singleton_self φ)
  · intro hx ψ hψ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    simp [hx]

/-- Restrict a representative functional along the inclusion of `U`, then
projectivize it.  The nonzero hypothesis is exactly the nonvanishing branch of
the restriction table. -/
noncomputable def restrictedCovector (U : Submodule 𝔽 V) (r : Covector 𝔽 V)
    (hr : U.subtype.dualMap r.rep ≠ 0) : Covector 𝔽 U :=
  Projectivization.mk 𝔽 (U.subtype.dualMap r.rep) hr

/-- Membership in the restricted hyperplane is the ambient hyperplane
condition on the underlying vector. -/
theorem mem_restrictedCovector_dualCoannihilator
    (U : Submodule 𝔽 V) (r : Covector 𝔽 V)
    (hr : U.subtype.dualMap r.rep ≠ 0) (x : U) :
    x ∈ (restrictedCovector 𝔽 V U r hr).submodule.dualCoannihilator ↔
      (x : V) ∈ r.submodule.dualCoannihilator := by
  rw [restrictedCovector, Projectivization.submodule_mk,
    Projectivization.submodule_eq,
    mem_span_dualCoannihilator_iff, mem_span_dualCoannihilator_iff,
    LinearMap.dualMap_apply]
  rfl

/-- The projectivized restricted functional has exactly the restricted
hyperplane indicator. -/
theorem restrictedCovector_restrictsTo
    (U : Submodule 𝔽 V) (k : ℕ) (r : Covector 𝔽 V)
    (hr : U.subtype.dualMap r.rep ≠ 0) :
    CovectorRestrictsTo 𝔽 V U k r (restrictedCovector 𝔽 V U r hr) := by
  classical
  intro W
  have hle :
      (Restriction.includeGrassmannian U W).1 ≤
          r.submodule.dualCoannihilator ↔
        W.1 ≤ (restrictedCovector 𝔽 V U r hr).submodule.dualCoannihilator := by
    constructor
    · intro h x hx
      apply (mem_restrictedCovector_dualCoannihilator 𝔽 V U r hr x).2
      apply h
      exact ⟨x, hx, rfl⟩
    · intro h _ hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (mem_restrictedCovector_dualCoannihilator 𝔽 V U r hr x).1 (h hx)
  simp only [hyperplaneIndicator]
  rw [if_congr hle rfl rfl]

/-- Either the functional vanishes on all of `U`, or its projectivized
restriction supplies the nonconstant covector row. -/
theorem covectorRestriction_dichotomy (U : Submodule 𝔽 V) (k : ℕ)
    (r : Covector 𝔽 V) :
    U ≤ r.submodule.dualCoannihilator ∨
      ∃ s : Covector 𝔽 U, CovectorRestrictsTo 𝔽 V U k r s := by
  classical
  by_cases hr : U.subtype.dualMap r.rep = 0
  · left
    intro x hx
    rw [Projectivization.submodule_eq,
      mem_span_dualCoannihilator_iff]
    have hzero := LinearMap.congr_fun hr (⟨x, hx⟩ : U)
    simpa [LinearMap.dualMap_apply] using hzero
  · right
    exact ⟨restrictedCovector 𝔽 V U r hr,
      restrictedCovector_restrictsTo 𝔽 V U k r hr⟩

@[simp]
theorem restrictsTo_zero (U : Submodule 𝔽 V) {k : ℕ} :
    RestrictsTo 𝔽 V U k (.zero : TrivialForm 𝔽 V k) .zero := by
  intro W
  rfl

@[simp]
theorem restrictsTo_one (U : Submodule 𝔽 V) {k : ℕ} :
    RestrictsTo 𝔽 V U k (.one : TrivialForm 𝔽 V k) .one := by
  intro W
  rfl

/-- Restriction commutes with Boolean complementation. -/
theorem RestrictsTo.complement {U : Submodule 𝔽 V} {k : ℕ}
    {t : TrivialForm 𝔽 V k} {s : TrivialForm 𝔽 U k}
    (h : RestrictsTo 𝔽 V U k t s) :
    RestrictsTo 𝔽 V U k
      (t.complement) (s.complement) := by
  intro W
  rw [TrivialForm.eval_complement, TrivialForm.eval_complement, h W]

/-- A contained ambient point has a canonical point representative in `U`. -/
noncomputable def containedPoint (U : Submodule 𝔽 V) (p : Point 𝔽 V)
    (hp : memSubspace 𝔽 V p U) : Point 𝔽 U :=
  (Restriction.pointEquivContained U).symm ⟨p, hp⟩

theorem include_containedPoint (U : Submodule 𝔽 V) (p : Point 𝔽 V)
    (hp : memSubspace 𝔽 V p U) :
    Restriction.includePoint U (containedPoint 𝔽 V U p hp) = p := by
  exact congrArg Subtype.val
    ((Restriction.pointEquivContained U).apply_symm_apply ⟨p, hp⟩)

/-- Restricting `x_p` keeps `x_p` when `p` lies in the smaller space. -/
theorem restrictsTo_point_of_mem (U : Submodule 𝔽 V) {k : ℕ}
    (p : Point 𝔽 V) (hp : memSubspace 𝔽 V p U) :
    RestrictsTo 𝔽 V U k (.point p)
      (.point (containedPoint 𝔽 V U p hp)) := by
  intro W
  simp only [TrivialForm.eval]
  let q := containedPoint 𝔽 V U p hp
  calc
    pointIndicator 𝔽 V p (Restriction.includeGrassmannian U W) =
        pointIndicator 𝔽 V (Restriction.includePoint U q)
          (Restriction.includeGrassmannian U W) := by
      exact congrArg
        (fun z => pointIndicator 𝔽 V z (Restriction.includeGrassmannian U W))
        (include_containedPoint 𝔽 V U p hp).symm
    _ = pointIndicator 𝔽 U q W :=
      Restriction.pointIndicator_includePoint U q W

/-- Restricting `x_p` gives zero when `p` is outside the smaller space. -/
theorem restrictsTo_point_of_not_mem (U : Submodule 𝔽 V) {k : ℕ}
    (p : Point 𝔽 V) (hp : ¬memSubspace 𝔽 V p U) :
    RestrictsTo 𝔽 V U k (.point p) .zero := by
  intro W
  simpa [TrivialForm.eval] using
    Restriction.pointIndicator_eq_zero_of_not_mem U p hp W

/-- Thus the two point-complement rows follow by complementation. -/
theorem restrictsTo_pointComplement_of_mem (U : Submodule 𝔽 V) {k : ℕ}
    (p : Point 𝔽 V) (hp : memSubspace 𝔽 V p U) :
    RestrictsTo 𝔽 V U k (.pointComplement p)
      (.pointComplement (containedPoint 𝔽 V U p hp)) :=
  (restrictsTo_point_of_mem 𝔽 V U (k := k) p hp).complement

theorem restrictsTo_pointComplement_of_not_mem (U : Submodule 𝔽 V) {k : ℕ}
    (p : Point 𝔽 V) (hp : ¬memSubspace 𝔽 V p U) :
    RestrictsTo 𝔽 V U k (.pointComplement p) .one :=
  (restrictsTo_point_of_not_mem 𝔽 V U (k := k) p hp).complement

/-- If the ambient covector vanishes on all of `U`, its hyperplane indicator
restricts to the constant-one form. -/
theorem restrictsTo_hyperplane_of_le (U : Submodule 𝔽 V) {k : ℕ}
    (r : Covector 𝔽 V) (hr : U ≤ r.submodule.dualCoannihilator) :
    RestrictsTo 𝔽 V U k (.hyperplane r) .one := by
  intro W
  have hW : (Restriction.includeGrassmannian U W).1 ≤
      r.submodule.dualCoannihilator :=
    (Restriction.includeGrassmannian_le U W).trans hr
  simp [TrivialForm.eval, hyperplaneIndicator, hW]

/-- Otherwise any local covector with the same indicator realizes the
nonconstant hyperplane row. -/
theorem restrictsTo_hyperplane_of_covectorRestriction
    (U : Submodule 𝔽 V) {k : ℕ} (r : Covector 𝔽 V) (s : Covector 𝔽 U)
    (hrs : CovectorRestrictsTo 𝔽 V U k r s) :
    RestrictsTo 𝔽 V U k (.hyperplane r) (.hyperplane s) := by
  intro W
  exact hrs W

theorem restrictsTo_hyperplaneComplement_of_le
    (U : Submodule 𝔽 V) {k : ℕ} (r : Covector 𝔽 V)
    (hr : U ≤ r.submodule.dualCoannihilator) :
    RestrictsTo 𝔽 V U k (.hyperplaneComplement r) .zero :=
  (restrictsTo_hyperplane_of_le 𝔽 V U (k := k) r hr).complement

theorem restrictsTo_hyperplaneComplement_of_covectorRestriction
    (U : Submodule 𝔽 V) {k : ℕ} (r : Covector 𝔽 V) (s : Covector 𝔽 U)
    (hrs : CovectorRestrictsTo 𝔽 V U k r s) :
    RestrictsTo 𝔽 V U k (.hyperplaneComplement r)
      (.hyperplaneComplement s) :=
  (restrictsTo_hyperplane_of_covectorRestriction 𝔽 V U
    (k := k) r s hrs).complement

/-- Coordinatewise restriction respects the sum `x_p + y_r`. -/
theorem restrictsTo_pointHyperplane
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r) (q : Point 𝔽 U) (s : Covector 𝔽 U)
    (hqs : ¬Incident 𝔽 U q s)
    (hp : RestrictsTo 𝔽 V U k (.point p) (.point q))
    (hr : RestrictsTo 𝔽 V U k (.hyperplane r) (.hyperplane s)) :
    RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr)
      (.pointHyperplane q s hqs) := by
  intro W
  simp only [TrivialForm.eval]
  have hpW :
      pointIndicator 𝔽 V p (Restriction.includeGrassmannian U W) =
        pointIndicator 𝔽 U q W := by
    simpa only [TrivialForm.eval] using hp W
  have hrW :
      hyperplaneIndicator 𝔽 V r (Restriction.includeGrassmannian U W) =
        hyperplaneIndicator 𝔽 U s W := by
    simpa only [TrivialForm.eval] using hr W
  rw [hpW, hrW]

/-- If the point disappears but the covector remains, the combined row reduces
to its hyperplane term. -/
theorem restrictsTo_pointHyperplane_of_point_zero
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r) (s : Covector 𝔽 U)
    (hp : RestrictsTo 𝔽 V U k (.point p) .zero)
    (hr : RestrictsTo 𝔽 V U k (.hyperplane r) (.hyperplane s)) :
    RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr) (.hyperplane s) := by
  intro W
  simpa [TrivialForm.eval] using congrArg₂ (· + ·) (hp W) (hr W)

/-- If the covector vanishes on `U`, nonincidence forces the point outside `U`,
and `x_p + y_r` restricts to one. -/
theorem restrictsTo_pointHyperplane_of_covector_le
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r) (hr : U ≤ r.submodule.dualCoannihilator) :
    RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr) .one := by
  have hp : ¬memSubspace 𝔽 V p U := fun hpU => hpr (hpU.trans hr)
  intro W
  have hx := restrictsTo_point_of_not_mem 𝔽 V U (k := k) p hp W
  have hy := restrictsTo_hyperplane_of_le 𝔽 V U (k := k) r hr W
  simpa [TrivialForm.eval] using congrArg₂ (· + ·) hx hy

/-- The three complement rows for `1-x_p-y_r` follow uniformly. -/
theorem restrictsTo_pointHyperplaneComplement
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r) (q : Point 𝔽 U) (s : Covector 𝔽 U)
    (hqs : ¬Incident 𝔽 U q s)
    (h : RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr)
      (.pointHyperplane q s hqs)) :
    RestrictsTo 𝔽 V U k (.pointHyperplaneComplement p r hpr)
      (.pointHyperplaneComplement q s hqs) := h.complement

theorem restrictsTo_pointHyperplaneComplement_of_point_zero
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r) (s : Covector 𝔽 U)
    (h : RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr) (.hyperplane s)) :
    RestrictsTo 𝔽 V U k (.pointHyperplaneComplement p r hpr)
      (.hyperplaneComplement s) := h.complement

theorem restrictsTo_pointHyperplaneComplement_of_covector_le
    (U : Submodule 𝔽 V) {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : ¬Incident 𝔽 V p r)
    (h : RestrictsTo 𝔽 V U k (.pointHyperplane p r hpr) .one) :
    RestrictsTo 𝔽 V U k (.pointHyperplaneComplement p r hpr) .zero :=
  h.complement

/-! ## The complete restriction operation -/

/-- Incidence is preserved when a contained point and a nonzero restricted
covector are both moved into a subspace. -/
theorem incident_containedPoint_restrictedCovector_iff
    (U : Submodule 𝔽 V) (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hp : memSubspace 𝔽 V p U) (hr : U.subtype.dualMap r.rep ≠ 0) :
    Incident 𝔽 U (containedPoint 𝔽 V U p hp)
        (restrictedCovector 𝔽 V U r hr) ↔ Incident 𝔽 V p r := by
  let q := containedPoint 𝔽 V U p hp
  calc
    Incident 𝔽 U q (restrictedCovector 𝔽 V U r hr) ↔
        Incident 𝔽 V (Restriction.includePoint U q) r := by
      induction q using Projectivization.ind with
      | h x hx =>
          simp only [Incident, Restriction.includePoint,
            Projectivization.map_mk, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem]
          exact mem_restrictedCovector_dualCoannihilator 𝔽 V U r hr x
    _ ↔ Incident 𝔽 V p r := by
      rw [include_containedPoint 𝔽 V U p hp]

noncomputable local instance restrictionTableDecidable (P : Prop) : Decidable P :=
  Classical.dec P

/-- Restrict any trivial form to a subspace.  Every branch is chosen so that
the paper's positive/negative polarity is preserved, including the cases in
which a point disappears or a covector vanishes identically. -/
noncomputable def restrictedTrivialForm (U : Submodule 𝔽 V) {k : ℕ} :
    TrivialForm 𝔽 V k → TrivialForm 𝔽 U k
  | .zero => .zero
  | .one => .one
  | .point p =>
      if hp : memSubspace 𝔽 V p U then
        .point (containedPoint 𝔽 V U p hp)
      else .zero
  | .pointComplement p =>
      if hp : memSubspace 𝔽 V p U then
        .pointComplement (containedPoint 𝔽 V U p hp)
      else .one
  | .hyperplane r =>
      if hr : U ≤ r.submodule.dualCoannihilator then .one
      else .hyperplane (restrictedCovector 𝔽 V U r (by
        intro hzero
        apply hr
        intro x hx
        rw [Projectivization.submodule_eq,
          mem_span_dualCoannihilator_iff]
        simpa [LinearMap.dualMap_apply] using
          LinearMap.congr_fun hzero (⟨x, hx⟩ : U)))
  | .hyperplaneComplement r =>
      if hr : U ≤ r.submodule.dualCoannihilator then .zero
      else .hyperplaneComplement (restrictedCovector 𝔽 V U r (by
        intro hzero
        apply hr
        intro x hx
        rw [Projectivization.submodule_eq,
          mem_span_dualCoannihilator_iff]
        simpa [LinearMap.dualMap_apply] using
          LinearMap.congr_fun hzero (⟨x, hx⟩ : U)))
  | .pointHyperplane p r hpr =>
      if hr : U ≤ r.submodule.dualCoannihilator then .one
      else
        let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        let s := restrictedCovector 𝔽 V U r hrs
        if hp : memSubspace 𝔽 V p U then
          let q := containedPoint 𝔽 V U p hp
          .pointHyperplane q s (by
            intro hqs
            exact hpr ((incident_containedPoint_restrictedCovector_iff
              𝔽 V U p r hp hrs).1 hqs))
        else .hyperplane s
  | .pointHyperplaneComplement p r hpr =>
      if hr : U ≤ r.submodule.dualCoannihilator then .zero
      else
        let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        let s := restrictedCovector 𝔽 V U r hrs
        if hp : memSubspace 𝔽 V p U then
          let q := containedPoint 𝔽 V U p hp
          .pointHyperplaneComplement q s (by
            intro hqs
            exact hpr ((incident_containedPoint_restrictedCovector_iff
              𝔽 V U p r hp hrs).1 hqs))
        else .hyperplaneComplement s

/-- The complete restriction operation realizes the pointwise restriction. -/
theorem restrictedTrivialForm_restrictsTo (U : Submodule 𝔽 V) {k : ℕ}
    (t : TrivialForm 𝔽 V k) :
    RestrictsTo 𝔽 V U k t (restrictedTrivialForm 𝔽 V U t) := by
  cases t with
  | zero => exact restrictsTo_zero 𝔽 V U
  | one => exact restrictsTo_one 𝔽 V U
  | point p =>
      by_cases hp : memSubspace 𝔽 V p U
      · simpa [restrictedTrivialForm, hp] using
          restrictsTo_point_of_mem 𝔽 V U (k := k) p hp
      · simpa [restrictedTrivialForm, hp] using
          restrictsTo_point_of_not_mem 𝔽 V U (k := k) p hp
  | pointComplement p =>
      by_cases hp : memSubspace 𝔽 V p U
      · simpa [restrictedTrivialForm, hp] using
          restrictsTo_pointComplement_of_mem 𝔽 V U (k := k) p hp
      · simpa [restrictedTrivialForm, hp] using
          restrictsTo_pointComplement_of_not_mem 𝔽 V U (k := k) p hp
  | hyperplane r =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · simpa [restrictedTrivialForm, hr] using
          restrictsTo_hyperplane_of_le 𝔽 V U (k := k) r hr
      · let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        simpa [restrictedTrivialForm, hr, hrs] using
          restrictsTo_hyperplane_of_covectorRestriction 𝔽 V U (k := k) r
            (restrictedCovector 𝔽 V U r hrs)
            (restrictedCovector_restrictsTo 𝔽 V U k r hrs)
  | hyperplaneComplement r =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · simpa [restrictedTrivialForm, hr] using
          restrictsTo_hyperplaneComplement_of_le 𝔽 V U (k := k) r hr
      · let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        simpa [restrictedTrivialForm, hr, hrs] using
          restrictsTo_hyperplaneComplement_of_covectorRestriction
            𝔽 V U (k := k) r (restrictedCovector 𝔽 V U r hrs)
            (restrictedCovector_restrictsTo 𝔽 V U k r hrs)
  | pointHyperplane p r hpr =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · simpa [restrictedTrivialForm, hr] using
          restrictsTo_pointHyperplane_of_covector_le
            𝔽 V U (k := k) p r hpr hr
      · let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        let s := restrictedCovector 𝔽 V U r hrs
        have hs := restrictedCovector_restrictsTo 𝔽 V U k r hrs
        by_cases hp : memSubspace 𝔽 V p U
        · let q := containedPoint 𝔽 V U p hp
          have hqs : ¬Incident 𝔽 U q s := fun h =>
            hpr ((incident_containedPoint_restrictedCovector_iff
              𝔽 V U p r hp hrs).1 h)
          simpa [restrictedTrivialForm, hr, hrs, hp, q, s] using
            restrictsTo_pointHyperplane 𝔽 V U p r hpr q s hqs
              (restrictsTo_point_of_mem 𝔽 V U (k := k) p hp) hs
        · simpa [restrictedTrivialForm, hr, hrs, hp, s] using
            restrictsTo_pointHyperplane_of_point_zero 𝔽 V U p r hpr s
              (restrictsTo_point_of_not_mem 𝔽 V U (k := k) p hp) hs
  | pointHyperplaneComplement p r hpr =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · have hbase := restrictsTo_pointHyperplane_of_covector_le
          𝔽 V U (k := k) p r hpr hr
        simpa [restrictedTrivialForm, hr] using
          restrictsTo_pointHyperplaneComplement_of_covector_le
            𝔽 V U (k := k) p r hpr hbase
      · let hrs : U.subtype.dualMap r.rep ≠ 0 := by
          intro hzero
          apply hr
          intro x hx
          rw [Projectivization.submodule_eq,
            mem_span_dualCoannihilator_iff]
          simpa [LinearMap.dualMap_apply] using
            LinearMap.congr_fun hzero (⟨x, hx⟩ : U)
        let s := restrictedCovector 𝔽 V U r hrs
        have hs := restrictedCovector_restrictsTo 𝔽 V U k r hrs
        by_cases hp : memSubspace 𝔽 V p U
        · let q := containedPoint 𝔽 V U p hp
          have hqs : ¬Incident 𝔽 U q s := fun h =>
            hpr ((incident_containedPoint_restrictedCovector_iff
              𝔽 V U p r hp hrs).1 h)
          have hbase := restrictsTo_pointHyperplane 𝔽 V U p r hpr q s hqs
            (restrictsTo_point_of_mem 𝔽 V U (k := k) p hp) hs
          have hbase' := restrictsTo_pointHyperplaneComplement
            𝔽 V U p r hpr q s hqs hbase
          simpa [restrictedTrivialForm, hr, hrs, hp, q, s] using hbase'
        · have hbase := restrictsTo_pointHyperplane_of_point_zero
            𝔽 V U p r hpr s
            (restrictsTo_point_of_not_mem 𝔽 V U (k := k) p hp) hs
          have hbase' := restrictsTo_pointHyperplaneComplement_of_point_zero
            𝔽 V U p r hpr s hbase
          simpa [restrictedTrivialForm, hr, hrs, hp, s] using hbase'

/-- Restriction preserves the positive/negative class in every degeneration
branch of the table. -/
theorem polarity_restrictedTrivialForm (U : Submodule 𝔽 V) {k : ℕ}
    (t : TrivialForm 𝔽 V k) :
    TrivialForm.polarity 𝔽 U (restrictedTrivialForm 𝔽 V U t) =
      TrivialForm.polarity 𝔽 V t := by
  cases t with
  | zero => rfl
  | one => rfl
  | point p =>
      by_cases hp : memSubspace 𝔽 V p U <;>
        simp [restrictedTrivialForm, hp, TrivialForm.polarity]
  | pointComplement p =>
      by_cases hp : memSubspace 𝔽 V p U <;>
        simp [restrictedTrivialForm, hp, TrivialForm.polarity]
  | hyperplane r =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator <;>
        simp [restrictedTrivialForm, hr, TrivialForm.polarity]
  | hyperplaneComplement r =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator <;>
        simp [restrictedTrivialForm, hr, TrivialForm.polarity]
  | pointHyperplane p r hpr =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · simp [restrictedTrivialForm, hr, TrivialForm.polarity]
      · by_cases hp : memSubspace 𝔽 V p U <;>
          simp [restrictedTrivialForm, hr, hp, TrivialForm.polarity]
  | pointHyperplaneComplement p r hpr =>
      by_cases hr : U ≤ r.submodule.dualCoannihilator
      · simp [restrictedTrivialForm, hr, TrivialForm.polarity]
      · by_cases hp : memSubspace 𝔽 V p U <;>
          simp [restrictedTrivialForm, hr, hp, TrivialForm.polarity]

/-! ## Interfaces to graph propagation -/

/-- The common ambient intersection, regarded as a submodule of the left
container. -/
def leftIntersection {n : ℕ} (W W' : Grassmannian 𝔽 V n) :
    Submodule 𝔽 W.1 :=
  ((W.1 ⊓ W'.1 : Submodule 𝔽 V)).comap W.1.subtype

/-- The same ambient intersection, regarded as a submodule of the right
container. -/
def rightIntersection {n : ℕ} (W W' : Grassmannian 𝔽 V n) :
    Submodule 𝔽 W'.1 :=
  ((W.1 ⊓ W'.1 : Submodule 𝔽 V)).comap W'.1.subtype

/-- The classification/uniqueness content needed for one adjacent pair.
Both local forms restrict to the common intersection with this polarity.
The concrete table lemmas above are intended to construct these comparisons. -/
structure AdjacentPolarityComparison {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) where
  intersectionPolarity : RestrictionPolarity
  leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k
  rightForm : TrivialForm 𝔽 (rightIntersection 𝔽 V W W') k
  left_restricts : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
    (data.trivialization W).form leftForm
  right_restricts : RestrictsTo 𝔽 W'.1 (rightIntersection 𝔽 V W W') k
    (data.trivialization W').form rightForm
  left_form_eq : TrivialForm.polarity 𝔽
    (leftIntersection 𝔽 V W W') leftForm = intersectionPolarity
  right_form_eq : TrivialForm.polarity 𝔽
    (rightIntersection 𝔽 V W W') rightForm = intersectionPolarity
  left_eq : data.localPolarity W = intersectionPolarity
  right_eq : data.localPolarity W' = intersectionPolarity

/-- The unconditional output of the complete restriction table.  Unlike
`AdjacentPolarityComparison`, this structure does not presuppose that the two
local polarities agree; it records that each restriction preserves its own
container's polarity. -/
structure AdjacentRestrictionPresentations {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) where
  leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k
  rightForm : TrivialForm 𝔽 (rightIntersection 𝔽 V W W') k
  left_restricts : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
    (data.trivialization W).form leftForm
  right_restricts : RestrictsTo 𝔽 W'.1 (rightIntersection 𝔽 V W W') k
    (data.trivialization W').form rightForm
  left_polarity : data.localPolarity W = TrivialForm.polarity 𝔽
    (leftIntersection 𝔽 V W W') leftForm
  right_polarity : data.localPolarity W' = TrivialForm.polarity 𝔽
    (rightIntersection 𝔽 V W W') rightForm

/-- The complete restriction table constructs polarity-preserving
presentations on both subtype models of every common intersection. -/
noncomputable def AdjacentRestrictionPresentations.ofRestrictionTable
    {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) :
    AdjacentRestrictionPresentations 𝔽 V data W W' where
  leftForm := restrictedTrivialForm 𝔽 W.1
    (leftIntersection 𝔽 V W W') (data.trivialization W).form
  rightForm := restrictedTrivialForm 𝔽 W'.1
    (rightIntersection 𝔽 V W W') (data.trivialization W').form
  left_restricts := restrictedTrivialForm_restrictsTo
    (𝔽 := 𝔽) (V := W.1) (leftIntersection 𝔽 V W W')
      (data.trivialization W).form
  right_restricts := restrictedTrivialForm_restrictsTo
    (𝔽 := 𝔽) (V := W'.1) (rightIntersection 𝔽 V W W')
      (data.trivialization W').form
  left_polarity := (polarity_restrictedTrivialForm
    (𝔽 := 𝔽) (V := W.1) (leftIntersection 𝔽 V W W')
      (data.trivialization W).form).symm
  right_polarity := (polarity_restrictedTrivialForm
    (𝔽 := 𝔽) (V := W'.1) (rightIntersection 𝔽 V W W')
      (data.trivialization W').form).symm

/-- Explicit adjacent restriction-table comparisons supply exactly the edge
hypothesis consumed by `RestrictionPropagation`. -/
theorem edgePolarityInvariant_of_comparisons {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    (data : LocalClassification (n := n) 𝔽 V f)
    (htable : ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
      GrassmannGraph.Adjacent 𝔽 V W W' →
        AdjacentPolarityComparison 𝔽 V data W W') :
    data.EdgePolarityInvariant := by
  intro W W' hWW'
  let h := htable hWW'
  exact h.left_eq.trans h.right_eq.symm

/-- The same packaging for a marker row on any induced graph. -/
def MarkerEdgeInvariant {X M : Type*} (G : SimpleGraph X)
    (marker : X → Option M) (m : M) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y →
    (marker x = some m ↔ marker y = some m)

end RestrictionTable

end GrassmannDegreeOne
