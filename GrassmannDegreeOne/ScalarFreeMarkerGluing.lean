import GrassmannDegreeOne.CovectorKernelGluing
import GrassmannDegreeOne.PropagatedPointReconstruction
import GrassmannDegreeOne.CoordinateRestrictionFiniteField

/-! # Unconditional marker gluing via scalar-free covector kernels -/

namespace GrassmannDegreeOne

universe uM

variable (K : Type*) [Field K]

/-- Point-marker gluing and scalar-free covector-kernel gluing together give
the full ambient marker reconstruction law. -/
theorem ambientMarkerGluingLaw_scalarFree
    (universeWitness : Type uM) :
    AmbientMarkerGluingLaw K universeWitness :=
  ambientMarkerGluingLaw_of_point_and_covector K universeWitness
    (pointBearingMarkerGluingLaw K universeWitness)
    (RestrictionTable.covectorBearingMarkerGluingLaw_kernel K universeWitness)

/-- The coordinate restriction Step 3 theorem is unconditional over every
finite field. -/
theorem coordinateRestrictionStep3_scalarFree [Finite K] :
    CoordinateRestrictionStep3 K :=
  coordinateRestrictionStep3_of_markerGluing_finiteField K
    (fun n => ambientMarkerGluingLaw_scalarFree K (Fin n → K))

end GrassmannDegreeOne
