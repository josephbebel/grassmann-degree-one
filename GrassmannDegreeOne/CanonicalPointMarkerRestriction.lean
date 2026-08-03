import GrassmannDegreeOne.RestrictionMarkerCoherence

/-!
# Canonical point markers under restriction and transport
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

/-- Restriction to a subspace containing the marked point preserves its sign
and replaces the point by the canonical contained representative. -/
theorem canonicalPointMarker_restrictedTrivialForm_of_eq_some
    {M : Type*} [AddCommGroup M] [Module K M]
    (U : Submodule K M) {k : ℕ} (t : TrivialForm K M k)
    (sign : PointMarkerSign) (p : Point K M)
    (hmarker : TrivialForm.canonicalPointMarker K M t = some (sign, p))
    (hp : memSubspace K M p U) :
    TrivialForm.canonicalPointMarker K U
        (RestrictionTable.restrictedTrivialForm K M U t) =
      some (sign, RestrictionTable.containedPoint K M U p hp) := by
  cases t with
  | zero => simp [TrivialForm.canonicalPointMarker] at hmarker
  | one => simp [TrivialForm.canonicalPointMarker] at hmarker
  | point q =>
      simp only [TrivialForm.canonicalPointMarker, Option.some.injEq,
        Prod.mk.injEq] at hmarker
      rcases hmarker with ⟨rfl, rfl⟩
      simp [RestrictionTable.restrictedTrivialForm, hp,
        TrivialForm.canonicalPointMarker]
  | pointComplement q =>
      simp only [TrivialForm.canonicalPointMarker, Option.some.injEq,
        Prod.mk.injEq] at hmarker
      rcases hmarker with ⟨rfl, rfl⟩
      simp [RestrictionTable.restrictedTrivialForm, hp,
        TrivialForm.canonicalPointMarker]
  | hyperplane r => simp [TrivialForm.canonicalPointMarker] at hmarker
  | hyperplaneComplement r =>
      simp [TrivialForm.canonicalPointMarker] at hmarker
  | pointHyperplane q r hqr =>
      simp only [TrivialForm.canonicalPointMarker, Option.some.injEq,
        Prod.mk.injEq] at hmarker
      rcases hmarker with ⟨rfl, rfl⟩
      have hnle : ¬U ≤ r.submodule.dualCoannihilator :=
        fun h => hqr (hp.trans h)
      simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
        TrivialForm.canonicalPointMarker]
  | pointHyperplaneComplement q r hqr =>
      simp only [TrivialForm.canonicalPointMarker, Option.some.injEq,
        Prod.mk.injEq] at hmarker
      rcases hmarker with ⟨rfl, rfl⟩
      have hnle : ¬U ≤ r.submodule.dualCoannihilator :=
        fun h => hqr (hp.trans h)
      simp [RestrictionTable.restrictedTrivialForm, hnle, hp,
        TrivialForm.canonicalPointMarker]

end GrassmannDegreeOne
