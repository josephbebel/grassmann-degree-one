import GrassmannDegreeOne.AmbientMarkerGluing
import GrassmannDegreeOne.CanonicalPointMarkerFullUniqueness
import GrassmannDegreeOne.CanonicalCovectorMarkerFullUniqueness

/-! # Discharging the combined canonical-marker uniqueness law -/

namespace GrassmannDegreeOne

universe uM

variable (K : Type*) [Field K]

theorem samePolarityCanonicalMarkerUnique
    (universeWitness : Type uM) :
    SamePolarityCanonicalMarkerUnique K universeWitness := by
  intro M _ _ _ k h2k hkM t s heval hpol
  constructor
  · intro m
    rw [canonicalPointMarker_eq_of_evaluationsEqual_samePolarity
      K t s h2k hkM heval hpol]
  · intro r
    rw [canonicalCovectorMarker_eq_of_evaluationsEqual_samePolarity
      K t s h2k hkM heval hpol]

end GrassmannDegreeOne
