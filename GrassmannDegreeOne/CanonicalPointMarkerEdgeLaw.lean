import GrassmannDegreeOne.CommonIntersectionMarkerFunctoriality
import GrassmannDegreeOne.CanonicalPointMarkerRestriction
import GrassmannDegreeOne.CanonicalPointMarkerFullUniqueness
import GrassmannDegreeOne.AmbientMarkerGluing

/-! # The canonical point-marker edge law -/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uM

variable (K : Type*) [Field K]

namespace RestrictionTable

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable [FiniteDimensional K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

private theorem canonicalPointMarkerMatches_of_adjacent
    (data : CoherentLocalClassification (n := n) K M f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (huniform : ∃ s : RestrictionPolarity,
      ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s)
    (p : Point K M) (sign : PointMarkerSign)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p)
    (hWW' : GrassmannGraph.Adjacent K M W.1 W'.1)
    (hmatch : CanonicalPointMarkerMatches K data p sign W) :
    CanonicalPointMarkerMatches K data p sign W' := by
  let R := AdjacentRestrictionPresentations.ofRestrictionTable K M
    data.toLocalClassification W.1 W'.1
  let e := intersectionLinearEquiv (𝔽 := K) (V := M) W.1 W'.1
  let P := CommonIntersectionPresentations.ofRestrictions
    data.toLocalClassification W.1 W'.1
    R.leftForm R.rightForm R.left_restricts R.right_restricts
    R.left_polarity R.right_polarity
  have hpI := containedPoint_mem_leftIntersection K W.1 W'.1 p W.2 W'.2
  have hleft :
      TrivialForm.canonicalPointMarker K
          (leftIntersection K M W.1 W'.1) R.leftForm =
        some (sign, containedPoint K W.1.1
          (leftIntersection K M W.1 W'.1)
          (containedPoint K M W.1.1 p W.2) hpI) := by
    apply canonicalPointMarker_restrictedTrivialForm_of_eq_some
      K (leftIntersection K M W.1 W'.1)
        (data.trivialization W.1).form sign
        (containedPoint K M W.1.1 p W.2)
    exact hmatch
  have heval : TrivialForm.EvaluationsEqual K
      (leftIntersection K M W.1 W'.1) R.leftForm
      (pullTrivialForm e R.rightForm) := by
    simpa [P, CommonIntersectionPresentations.ofRestrictions,
      CommonIntersectionPresentations.ofRightTransport,
      RightRestrictionTransport.ofRestriction, e] using P.evaluationsEqual
  obtain ⟨s, hs⟩ := huniform
  have hpol : TrivialForm.polarity K
      (leftIntersection K M W.1 W'.1) R.leftForm =
      TrivialForm.polarity K (leftIntersection K M W.1 W'.1)
        (pullTrivialForm e R.rightForm) := by
    rw [← R.left_polarity, polarity_pullTrivialForm,
      ← R.right_polarity, hs W.1, hs W'.1]
  have hdim := finrank_leftIntersection_of_adjacent
    (𝔽 := K) (V := M) hWW'
  have hmarkers := canonicalPointMarker_eq_of_evaluationsEqual_samePolarity
    K R.leftForm (pullTrivialForm e R.rightForm) h2k (by omega)
      heval hpol
  have hpulled :
      TrivialForm.canonicalPointMarker K
          (leftIntersection K M W.1 W'.1)
          (pullTrivialForm e R.rightForm) =
        some (sign, containedPoint K W.1.1
          (leftIntersection K M W.1 W'.1)
          (containedPoint K M W.1.1 p W.2) hpI) := by
    rw [← hmarkers]
    exact hleft
  rw [canonicalPointMarker_pullTrivialForm] at hpulled
  cases hraw : TrivialForm.canonicalPointMarker K
      (rightIntersection K M W.1 W'.1) R.rightForm with
  | none => simp [hraw] at hpulled
  | some m =>
      rcases m with ⟨sign', q⟩
      simp only [hraw, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hpulled
      rcases hpulled with ⟨hsign, hq⟩
      subst sign'
      have hraw' : TrivialForm.canonicalPointMarker K
          (rightIntersection K M W.1 W'.1) R.rightForm =
          some (sign, q) := hraw
      obtain ⟨p', hp', hmarker', hq'⟩ :=
        exists_canonicalPointMarker_of_restrictedTrivialForm_eq_some
          K (rightIntersection K M W.1 W'.1)
            (data.trivialization W'.1).form sign q (by
              simpa [R, AdjacentRestrictionPresentations.ofRestrictionTable,
                CoherentLocalClassification.toLocalClassification]
                using hraw')
      have hamb : p = Restriction.includePoint W'.1.1 p' := by
        calc
          p = Restriction.includePoint W.1.1
              (containedPoint K M W.1.1 p W.2) :=
            (include_containedPoint K M W.1.1 p W.2).symm
          _ = Restriction.includePoint W.1.1
              (Restriction.includePoint (leftIntersection K M W.1 W'.1)
                (containedPoint K W.1.1 (leftIntersection K M W.1 W'.1)
                  (containedPoint K M W.1.1 p W.2) hpI)) := by
            rw [include_containedPoint K W.1.1
              (leftIntersection K M W.1 W'.1)
              (containedPoint K M W.1.1 p W.2) hpI]
          _ = Restriction.includePoint W.1.1
              (Restriction.includePoint (leftIntersection K M W.1 W'.1)
                (pullPoint e q)) := by rw [hq]
          _ = Restriction.includePoint W'.1.1
              (Restriction.includePoint (rightIntersection K M W.1 W'.1) q) :=
                includePoint_pullPoint_intersectionLinearEquiv K W.1 W'.1 q
          _ = Restriction.includePoint W'.1.1 p' := by
                rw [hq', include_containedPoint K W'.1.1
                  (rightIntersection K M W.1 W'.1) p' hp']
      have hpEq : containedPoint K M W'.1.1 p W'.2 = p' := by
        apply Projectivization.map_injective W'.1.1.subtype
          W'.1.1.injective_subtype
        change Restriction.includePoint W'.1.1
            (containedPoint K M W'.1.1 p W'.2) =
          Restriction.includePoint W'.1.1 p'
        rw [include_containedPoint K M W'.1.1 p W'.2]
        exact hamb
      unfold CanonicalPointMarkerMatches
      change TrivialForm.canonicalPointMarker K W'.1.1
        (data.trivialization W'.1).form = _
      rw [hpEq]
      exact hmarker'

end RestrictionTable

/-- Adjacent fixed-point containers carry the same canonical signed point
marker in the uniform-polarity range. -/
theorem canonicalPointMarkerEdgeLaw
    (universeWitness : Type uM) :
    CanonicalPointMarkerEdgeLaw K universeWitness := by
  intro M _ _ _ k n f data h2k hkn huniform p sign W W' hWW'
  constructor
  · exact RestrictionTable.canonicalPointMarkerMatches_of_adjacent
      K data h2k hkn huniform p sign W W' hWW'
  · exact RestrictionTable.canonicalPointMarkerMatches_of_adjacent
      K data h2k hkn huniform p sign W' W hWW'.symm

end GrassmannDegreeOne
