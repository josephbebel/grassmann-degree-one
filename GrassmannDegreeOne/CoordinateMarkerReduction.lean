import GrassmannDegreeOne.AmbientMarkerGluing
import GrassmannDegreeOne.CoordinateRestrictionFiniteField

/-!
# Coordinate restriction reduced to local marker laws

This module composes the marker-propagation reductions with the exact
finite-field boundary theorem.  It records the four precise local statements
that remain sufficient for coordinate restriction Step 3.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- The remaining coordinate marker inputs: adjacent-edge identification for
point and covector markers, followed by reconstruction once either marker has
propagated through its connected graph. -/
def CoordinateMarkerResidualLaws : Prop :=
  (∀ n : ℕ, CanonicalPointMarkerEdgeLaw K (Fin n → K)) ∧
  (∀ n : ℕ, CanonicalCovectorMarkerEdgeLaw K (Fin n → K)) ∧
  (∀ n : ℕ, PropagatedPointReconstructionLaw K (Fin n → K)) ∧
  ∀ n : ℕ, PropagatedCovectorReconstructionLaw K (Fin n → K)

/-- The four local marker laws imply ambient marker gluing in every coordinate
dimension. -/
theorem coordinateAmbientMarkerGluing_of_residualLaws
    (h : CoordinateMarkerResidualLaws K) :
    ∀ n : ℕ, AmbientMarkerGluingLaw K (Fin n → K) := by
  intro n
  have hpoint : PointBearingMarkerGluingLaw K (Fin n → K) :=
    pointBearingMarkerGluingLaw_of_edge_and_reconstruction K (Fin n → K)
      (h.1 n) (h.2.2.1 n)
  have hcovector : CovectorBearingMarkerGluingLaw K (Fin n → K) :=
    covectorBearingMarkerGluingLaw_of_edge_and_reconstruction K (Fin n → K)
      (h.2.1 n) (h.2.2.2 n)
  exact ambientMarkerGluingLaw_of_point_and_covector K (Fin n → K)
    hpoint hcovector

/-- Consequently the four local marker laws imply coordinate restriction
Step 3 over every finite field; boundary support counts are unconditional. -/
theorem coordinateRestrictionStep3_of_markerResidualLaws
    (h : CoordinateMarkerResidualLaws K) :
    CoordinateRestrictionStep3 K :=
  coordinateRestrictionStep3_of_markerGluing_finiteField K
    (coordinateAmbientMarkerGluing_of_residualLaws K h)

end GrassmannDegreeOne
