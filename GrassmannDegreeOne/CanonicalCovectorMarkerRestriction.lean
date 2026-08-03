import GrassmannDegreeOne.RestrictionMarkerCoherence

/-! # Canonical covector markers under restriction -/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]

private theorem not_le_dualCoannihilator_of_dualMap_ne_zero
    {M : Type*} [AddCommGroup M] [Module K M]
    (U : Submodule K M) (r : Covector K M)
    (hr : U.subtype.dualMap r.rep ≠ 0) :
    ¬U ≤ r.submodule.dualCoannihilator := by
  intro hle
  apply hr
  ext x
  simp only [LinearMap.dualMap_apply, LinearMap.zero_apply]
  apply (RestrictionTable.mem_span_dualCoannihilator_iff K r.rep (x : M)).1
  rw [← Projectivization.submodule_eq]
  exact hle x.2

/-- Restriction along a subspace on which the marked covector is nonzero
preserves the covector constructor and replaces it by canonical projective
restriction. -/
theorem canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
    {M : Type*} [AddCommGroup M] [Module K M]
    (U : Submodule K M) {k : ℕ} (t : TrivialForm K M k)
    (r : Covector K M)
    (hmarker : TrivialForm.canonicalCovectorMarker K M t = some r)
    (hr : U.subtype.dualMap r.rep ≠ 0) :
    TrivialForm.canonicalCovectorMarker K U
        (RestrictionTable.restrictedTrivialForm K M U t) =
      some (RestrictionTable.restrictedCovector K M U r hr) := by
  have hnle := not_le_dualCoannihilator_of_dualMap_ne_zero K U r hr
  cases t with
  | zero => simp [TrivialForm.canonicalCovectorMarker] at hmarker
  | one => simp [TrivialForm.canonicalCovectorMarker] at hmarker
  | point p => simp [TrivialForm.canonicalCovectorMarker] at hmarker
  | pointComplement p =>
      simp [TrivialForm.canonicalCovectorMarker] at hmarker
  | hyperplane s =>
      simp only [TrivialForm.canonicalCovectorMarker, Option.some.injEq]
        at hmarker
      subst s
      simp [RestrictionTable.restrictedTrivialForm, hnle,
        TrivialForm.canonicalCovectorMarker]
  | hyperplaneComplement s =>
      simp only [TrivialForm.canonicalCovectorMarker, Option.some.injEq]
        at hmarker
      subst s
      simp [RestrictionTable.restrictedTrivialForm, hnle,
        TrivialForm.canonicalCovectorMarker]
  | pointHyperplane p s hps =>
      simp only [TrivialForm.canonicalCovectorMarker, Option.some.injEq]
        at hmarker
      subst s
      by_cases hp : memSubspace K M p U
      · simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
          TrivialForm.canonicalCovectorMarker]
      · simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
          TrivialForm.canonicalCovectorMarker]
  | pointHyperplaneComplement p s hps =>
      simp only [TrivialForm.canonicalCovectorMarker, Option.some.injEq]
        at hmarker
      subst s
      by_cases hp : memSubspace K M p U
      · simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
          TrivialForm.canonicalCovectorMarker]
      · simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
          TrivialForm.canonicalCovectorMarker]

end GrassmannDegreeOne
