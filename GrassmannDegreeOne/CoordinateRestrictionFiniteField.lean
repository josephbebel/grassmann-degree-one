import GrassmannDegreeOne.CoordinateRestrictionReconstruction
import GrassmannDegreeOne.RestrictionBoundaryExactCounts

/-!
# Finite-field boundary input for coordinate restriction

The exact codimension-one support counts discharge the boundary-polarity
input to restriction Step 3.  Consequently ambient marker gluing is now its
only remaining hypothesis over a finite field.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- Exact finite-projective support enumeration supplies boundary polarity in
every coordinate universe. -/
theorem coordinateBoundaryPolarityLaw_finiteField :
    CoordinateBoundaryPolarityLaw K := by
  intro n k h2k
  exact TrivialForm.codimensionOnePolarityUnique K (Fin n → K) h2k

/-- Over a finite field, ambient marker gluing alone implies coordinate
restriction Step 3. -/
theorem coordinateRestrictionStep3_of_markerGluing_finiteField
    (hglue : ∀ n : ℕ, AmbientMarkerGluingLaw K (Fin n → K)) :
    CoordinateRestrictionStep3 K :=
  coordinateRestrictionStep3_of_markerGluing K
    (coordinateBoundaryPolarityLaw_finiteField K) hglue

end GrassmannDegreeOne
