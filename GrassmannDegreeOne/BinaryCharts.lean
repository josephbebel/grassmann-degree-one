import GrassmannDegreeOne.BinaryFanoChart
import GrassmannDegreeOne.BinaryPG4Chart

/-!
# Completed intrinsic charts for the binary base case

This module combines the independent projective-space and Fano-plane chart
constructions and exposes the bridge required by the intrinsic proof.
-/

namespace GrassmannDegreeOne.Binary

/-- The intrinsic binary geometry has all finite charts required by the
coefficient-transport argument. -/
theorem hasFiniteGeometryCharts : HasFiniteGeometryCharts :=
  ⟨nonemptyPG4Chart, fanoChart_nonempty⟩

/-- The standard projective chart satisfies the generic transport laws, so
the intrinsic binary bridge is unconditional. -/
theorem hasIntrinsicBinaryBridge : HasIntrinsicBinaryBridge := by
  obtain ⟨chart⟩ := hasFiniteGeometryCharts.1
  exact ⟨chart, chartTransportLaws chart⟩

end GrassmannDegreeOne.Binary
