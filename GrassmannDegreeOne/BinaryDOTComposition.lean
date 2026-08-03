import GrassmannDegreeOne.BinaryCPropagation
import GrassmannDegreeOne.BinaryPG4Chart

/-!
# Final composition for binary degree-one triviality

This file composes the intrinsic classification, local coefficient transport,
plane-type propagation, and the global `C₊`/`C₋` coefficient bridge.  In the
`C₋` branch the bridge applies Boolean complementation and transforms the
coefficients into `C₊`.
-/

namespace GrassmannDegreeOne.Binary

noncomputable local instance : Fintype Point4 := Fintype.ofFinite Point4

/-- The eight intrinsic trivial forms are closed under Boolean
complementation. -/
theorem IsTrivial.complement {f : Line4 → ℝ} (hf : IsTrivial f) :
    IsTrivial (binaryFunctionComplement f) := by
  rcases hf with hzero | hone | hpoint | hplane | hcombined
  · right; left
    funext L
    simp [binaryFunctionComplement, hzero]
  · left
    funext L
    simp [binaryFunctionComplement, hone]
  · right; right; left
    obtain ⟨p, hp | hp⟩ := hpoint
    · refine ⟨p, Or.inr ?_⟩
      funext L
      simp [binaryFunctionComplement, hp]
    · refine ⟨p, Or.inl ?_⟩
      funext L
      simp [binaryFunctionComplement, hp]
  · right; right; right; left
    obtain ⟨H, hH | hH⟩ := hplane
    · refine ⟨H, Or.inr ?_⟩
      funext L
      simp [binaryFunctionComplement, hH]
    · refine ⟨H, Or.inl ?_⟩
      funext L
      simp [binaryFunctionComplement, hH]
  · right; right; right; right
    obtain ⟨p, H, hpH, hsum | hcomplement⟩ := hcombined
    · refine ⟨p, H, hpH, Or.inr ?_⟩
      funext L
      simp [binaryFunctionComplement, hsum]
      ring
    · refine ⟨p, H, hpH, Or.inl ?_⟩
      funext L
      simp [binaryFunctionComplement, hcomplement]
      ring

/-- If the complement of `f` is trivial, then so is `f`. -/
theorem isTrivial_of_complement_isTrivial {f : Line4 → ℝ}
    (hf : IsTrivial (binaryFunctionComplement f)) : IsTrivial f := by
  have htwice := hf.complement
  have hcc : binaryFunctionComplement (binaryFunctionComplement f) = f := by
    funext L
    simp [binaryFunctionComplement]
  rw [hcc] at htwice
  exact htwice

/-- Unconditional plane-type uniformity, the global `D` count, and the
`C₊/C₋` bridge imply binary degree-one triviality. -/
theorem dot_of_coefficient_bridges
    (hCbridge : UniformCToCPlusOrComplementData) : DOT := by
  letI := Fintype.ofFinite Point4
  intro f hbool hdegree
  obtain ⟨c, hexp⟩ :=
    exists_globalCoefficientExpansion_of_hasDegreeOne f hdegree
  have hbool' : ∀ L, f L = 0 ∨ f L = 1 := hbool
  obtain ⟨t, ht⟩ :=
    ambientPlane_coefficientType_uniform hbool' hexp
  have htypeC : ∀ A : Plane4,
      (ambientPlaneCoefficientData hbool' hexp A).coefficientType = .C := by
    cases t with
    | C => exact ht
    | D =>
        exfalso
        exact globalDCountingExclusion f c hbool' hexp ht
  rcases hCbridge f c hbool' hexp htypeC with hdata | hdata
  · let data := Classical.choice hdata
    exact data.isTrivial (chartTransportLaws standardPG4Chart)
  · let data := Classical.choice hdata
    apply isTrivial_of_complement_isTrivial
    exact data.isTrivial (chartTransportLaws standardPG4Chart)

/-- A compact package for the final coefficient input. -/
structure BinaryFinalCoefficientBridges : Prop where
  cPlusOrComplement : UniformCToCPlusOrComplementData

theorem BinaryFinalCoefficientBridges.dot
    (h : BinaryFinalCoefficientBridges) : DOT :=
  dot_of_coefficient_bridges h.cPlusOrComplement

/-- Proposition 5.1: every Boolean degree-one function on `J₂(4,2)` is
trivial. -/
theorem dot : DOT :=
  dot_of_coefficient_bridges uniformCToCPlusOrComplementData

end GrassmannDegreeOne.Binary
