import GrassmannDegreeOne.CovectorRatioExtraction
import GrassmannDegreeOne.CommonIntersectionMarkerFunctoriality
import GrassmannDegreeOne.CanonicalCovectorMarkerRestriction
import GrassmannDegreeOne.CanonicalCovectorMarkerFullUniqueness

/-! # Adjacent projective compatibility of intrinsic covector markers -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]

private theorem restricted_covectorMarker_none_of_none
    (U : Submodule K M) {k : ℕ} (t : TrivialForm K M k)
    (hm : TrivialForm.canonicalCovectorMarker K M t = none) :
    TrivialForm.canonicalCovectorMarker K U
      (restrictedTrivialForm K M U t) = none := by
  cases hr : TrivialForm.canonicalCovectorMarker K U
      (restrictedTrivialForm K M U t) with
  | none => rfl
  | some q =>
      obtain ⟨r, -, hup, -⟩ :=
        exists_canonicalCovectorMarker_of_restrictedTrivialForm_eq_some
          K U t q hr
      rw [hm] at hup
      contradiction

private theorem restricted_covectorMarker_none_of_some_of_zero
    (U : Submodule K M) {k : ℕ} (t : TrivialForm K M k)
    (s : Covector K M)
    (hm : TrivialForm.canonicalCovectorMarker K M t = some s)
    (hz : U.subtype.dualMap s.rep = 0) :
    TrivialForm.canonicalCovectorMarker K U
      (restrictedTrivialForm K M U t) = none := by
  cases hr : TrivialForm.canonicalCovectorMarker K U
      (restrictedTrivialForm K M U t) with
  | none => rfl
  | some q =>
      obtain ⟨r, hne, hup, -⟩ :=
        exists_canonicalCovectorMarker_of_restrictedTrivialForm_eq_some
          K U t q hr
      have hrs : r = s := Option.some.inj (hup.symm.trans hm)
      subst r
      exact (hne hz).elim

variable [FiniteDimensional K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

/-- Common-intersection uniqueness gives the projective proportionality
dichotomy needed to extract adjacent covector ratios. -/
theorem adjacentCanonicalCovectorProjectiveCompatibility
    (data : CoherentLocalClassification (n := n) K M f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (huniform : ∃ s : RestrictionPolarity,
      ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) :
    AdjacentCanonicalCovectorProjectiveCompatibility K data := by
  intro W W' hWW'
  let R := AdjacentRestrictionPresentations.ofRestrictionTable K M
    data.toLocalClassification W W'
  let e := intersectionLinearEquiv (𝔽 := K) (V := M) W W'
  let P := CommonIntersectionPresentations.ofRestrictions
    data.toLocalClassification W W'
    R.leftForm R.rightForm R.left_restricts R.right_restricts
    R.left_polarity R.right_polarity
  have heval : TrivialForm.EvaluationsEqual K
      (leftIntersection K M W W') R.leftForm
      (pullTrivialForm e R.rightForm) := by
    simpa [P, CommonIntersectionPresentations.ofRestrictions,
      CommonIntersectionPresentations.ofRightTransport,
      RightRestrictionTransport.ofRestriction, e] using P.evaluationsEqual
  obtain ⟨pol, hpolAll⟩ := huniform
  have hpol : TrivialForm.polarity K (leftIntersection K M W W') R.leftForm =
      TrivialForm.polarity K (leftIntersection K M W W')
        (pullTrivialForm e R.rightForm) := by
    rw [← R.left_polarity, polarity_pullTrivialForm,
      ← R.right_polarity, hpolAll W, hpolAll W']
  have hdim := finrank_leftIntersection_of_adjacent
    (𝔽 := K) (V := M) hWW'
  have hmarkers := canonicalCovectorMarker_eq_of_evaluationsEqual_samePolarity
    K R.leftForm (pullTrivialForm e R.rightForm) h2k (by omega) heval hpol
  have hmarkerEq : TrivialForm.canonicalCovectorMarker K
      (leftIntersection K M W W') R.leftForm =
      (TrivialForm.canonicalCovectorMarker K
        (rightIntersection K M W W') R.rightForm).map (pullCovector e) :=
    hmarkers.trans (canonicalCovectorMarker_pullTrivialForm K e R.rightForm)
  cases hmW : data.covectorMarker W with
  | none =>
      cases hmW' : data.covectorMarker W' with
      | none =>
          left
          intro x hxW hxW'
          simp [canonicalCovectorFunctional, hmW, hmW']
      | some t =>
          by_cases ht : (rightIntersection K M W W').subtype.dualMap t.rep = 0
          · left
            intro x hxW hxW'
            constructor
            · simp [canonicalCovectorFunctional, hmW]
            · have := LinearMap.congr_fun ht
                (⟨⟨x, hxW'⟩, ⟨hxW, hxW'⟩⟩ : rightIntersection K M W W')
              simpa [canonicalCovectorFunctional, hmW'] using this
          · have hl : TrivialForm.canonicalCovectorMarker K
                (leftIntersection K M W W') R.leftForm = none := by
              simpa [R, AdjacentRestrictionPresentations.ofRestrictionTable] using
                restricted_covectorMarker_none_of_none K
                  (leftIntersection K M W W')
                  (data.toLocalClassification.trivialization W).form hmW
            have hr := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
              K (rightIntersection K M W W')
                (data.toLocalClassification.trivialization W').form
                t hmW' ht
            change TrivialForm.canonicalCovectorMarker K
              (rightIntersection K M W W') R.rightForm = _ at hr
            have : False := by
              rw [hl, hr] at hmarkerEq
              simp at hmarkerEq
            contradiction
  | some s =>
      cases hmW' : data.covectorMarker W' with
      | none =>
          by_cases hs : (leftIntersection K M W W').subtype.dualMap s.rep = 0
          · left
            intro x hxW hxW'
            constructor
            · have := LinearMap.congr_fun hs
                (⟨⟨x, hxW⟩, ⟨hxW, hxW'⟩⟩ : leftIntersection K M W W')
              simpa [canonicalCovectorFunctional, hmW] using this
            · simp [canonicalCovectorFunctional, hmW']
          · have hl := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
              K (leftIntersection K M W W')
                (data.toLocalClassification.trivialization W).form
                s hmW hs
            change TrivialForm.canonicalCovectorMarker K
              (leftIntersection K M W W') R.leftForm = _ at hl
            have hr : TrivialForm.canonicalCovectorMarker K
                (rightIntersection K M W W') R.rightForm = none := by
              simpa [R, AdjacentRestrictionPresentations.ofRestrictionTable] using
                restricted_covectorMarker_none_of_none K
                  (rightIntersection K M W W')
                  (data.toLocalClassification.trivialization W').form hmW'
            have : False := by
              rw [hl, hr] at hmarkerEq
              simp at hmarkerEq
            contradiction
      | some t =>
          by_cases hs : (leftIntersection K M W W').subtype.dualMap s.rep = 0
          · have hl : TrivialForm.canonicalCovectorMarker K
                (leftIntersection K M W W') R.leftForm = none := by
              simpa [R, AdjacentRestrictionPresentations.ofRestrictionTable] using
                restricted_covectorMarker_none_of_some_of_zero K
                  (leftIntersection K M W W')
                  (data.toLocalClassification.trivialization W).form s hmW hs
            have ht : (rightIntersection K M W W').subtype.dualMap t.rep = 0 := by
              by_contra ht
              have hr := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
                K (rightIntersection K M W W')
                  (data.toLocalClassification.trivialization W').form
                  t hmW' ht
              change TrivialForm.canonicalCovectorMarker K
                (rightIntersection K M W W') R.rightForm = _ at hr
              rw [hl, hr] at hmarkerEq
              simp at hmarkerEq
            left
            intro x hxW hxW'
            constructor
            · have := LinearMap.congr_fun hs
                (⟨⟨x, hxW⟩, ⟨hxW, hxW'⟩⟩ : leftIntersection K M W W')
              simpa [canonicalCovectorFunctional, hmW] using this
            · have := LinearMap.congr_fun ht
                (⟨⟨x, hxW'⟩, ⟨hxW, hxW'⟩⟩ : rightIntersection K M W W')
              simpa [canonicalCovectorFunctional, hmW'] using this
          · have ht : (rightIntersection K M W W').subtype.dualMap t.rep ≠ 0 := by
              intro ht
              have hl := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
                K (leftIntersection K M W W')
                  (data.toLocalClassification.trivialization W).form
                  s hmW hs
              change TrivialForm.canonicalCovectorMarker K
                (leftIntersection K M W W') R.leftForm = _ at hl
              have hr : TrivialForm.canonicalCovectorMarker K
                  (rightIntersection K M W W') R.rightForm = none := by
                simpa [R, AdjacentRestrictionPresentations.ofRestrictionTable] using
                  restricted_covectorMarker_none_of_some_of_zero K
                    (rightIntersection K M W W')
                    (data.toLocalClassification.trivialization W').form t hmW' ht
              rw [hl, hr] at hmarkerEq
              simp at hmarkerEq
            have hl := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
              K (leftIntersection K M W W')
                (data.toLocalClassification.trivialization W).form s hmW hs
            have hr := canonicalCovectorMarker_restrictedTrivialForm_of_eq_some
              K (rightIntersection K M W W')
                (data.toLocalClassification.trivialization W').form t hmW' ht
            change TrivialForm.canonicalCovectorMarker K
              (leftIntersection K M W W') R.leftForm = _ at hl
            change TrivialForm.canonicalCovectorMarker K
              (rightIntersection K M W W') R.rightForm = _ at hr
            rw [hl, hr] at hmarkerEq
            simp only [Option.map_some, Option.some.injEq] at hmarkerEq
            right
            obtain ⟨a, ha⟩ := exists_covectorOverlapRatio_of_restrictedCovector_eq
              K W W' s t hs ht hmarkerEq
            refine ⟨a, ?_⟩
            intro x hxW hxW'
            simpa [CovectorOverlapRatio, canonicalCovectorFunctional,
              hmW, hmW'] using ha x hxW hxW'

end RestrictionTable

end GrassmannDegreeOne
