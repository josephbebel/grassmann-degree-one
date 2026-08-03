import GrassmannDegreeOne.AffineRamseyGlobalFourValues
import GrassmannDegreeOne.GeneralHomogeneousReference
import GrassmannDegreeOne.HyperplaneCoordinateCount

/-! # Boolean-complement polarity normalization -/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Real coefficient reflection belonging to Boolean complementation. -/
noncomputable def reflectedRealCoefficient
    (c : Point K V → ℝ) : Point K V → ℝ :=
  fun p ↦ 1 / ((Nat.card K : ℝ) + 1) - c p

/-- Reflection turns an expansion of `f` into an expansion of `1-f`. -/
theorem reflectedRealCoefficient_expansion
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hc : IsCoefficientExpansion K V f c) :
    IsCoefficientExpansion K V (functionComplement K V f)
      (reflectedRealCoefficient K c) := by
  classical
  intro L
  rw [functionComplement, hc L]
  unfold reflectedRealCoefficient
  have hcount := sum_pointIndicator K V 2 L
  norm_num [projectivePointNumber] at hcount
  calc
    1 - ∑ p : Point K V, c p * pointIndicator K V p L =
        (1 / ((Nat.card K : ℝ) + 1)) *
            (∑ p : Point K V, pointIndicator K V p L) -
          ∑ p : Point K V, c p * pointIndicator K V p L := by
      rw [hcount]
      field_simp
    _ = ∑ p : Point K V,
        (1 / ((Nat.card K : ℝ) + 1) - c p) *
          pointIndicator K V p L := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring

/-- The standard finite plane palette is closed under coefficient
reflection. -/
theorem reflectedRealCoefficient_mem_palette
    {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (B : PlaneIncidenceBasis K U) {x : ℝ}
    (hx : x ∈ PlaneCoefficientPalette K U B) :
    1 / ((Nat.card K : ℝ) + 1) - x ∈
      PlaneCoefficientPalette K U B := by
  rcases hx with ⟨⟨b, p⟩, rfl⟩
  let g := realBooleanPlaneValue K U b
  let c := PlaneIncidenceBasis.coefficient K U B g
  have hg : IsBoolean K U g := by
    intro L
    by_cases h : b L <;> simp [g, realBooleanPlaneValue, h]
  have hc : IsCoefficientExpansion K U g c :=
    PlaneIncidenceBasis.coefficient_expansion K U B g
  exact coefficient_mem_planeCoefficientPalette K U B
    (functionComplement K U g) (reflectedRealCoefficient K c)
    hg.complement (reflectedRealCoefficient_expansion K hc) p

/-- A homogeneous reference value `1/(q+1)` becomes zero after reflection. -/
theorem reflectedRealCoefficient_zero_on_subspace
    (c : Point K V → ℝ) (S : Submodule K V)
    (hconstant : ∀ p : Point K V, memSubspace K V p S →
      c p = 1 / ((Nat.card K : ℝ) + 1)) :
    ∀ p : Point K V, memSubspace K V p S →
      reflectedRealCoefficient K c p = 0 := by
  intro p hp
  simp [reflectedRealCoefficient, hconstant p hp]

/-- Membership in the real standard four-value palette. -/
def InRealFourValues (x : ℝ) : Prop :=
  x = 0 ∨ x = 1 ∨
    x = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
    x = 1 / (Nat.card K : ℝ)

/-- Unconditional polarity-normalized conclusion from a homogeneous
reference subspace: either `c` or its Boolean-complement reflection has the
standard four-value palette globally. -/
theorem exists_orientedGlobalFourValueDimensionBound
    {R : Type*} [AddCommGroup R] [Module K R]
    [Fintype (Point K R)] [Fintype (Grassmannian K R 2)]
    [FiniteDimensional K V] [Fintype (Point K V)]
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ)
        (d : ℝ),
        IsBoolean K V f → IsCoefficientExpansion K V f c →
        (∀ q, c q ∈ PlaneCoefficientPalette K R B) →
        (∀ q : Point K V, memSubspace K V q S → c q = d) →
        (d = 0 ∨ d = 1 / ((Nat.card K : ℝ) + 1)) →
        n + 1 ≤ Module.finrank K S →
        (∀ q : Point K V, InRealFourValues K (c q)) ∨
          ∀ q : Point K V,
            InRealFourValues K (reflectedRealCoefficient K c q) := by
  classical
  obtain ⟨n, hn⟩ := exists_globalFourValueDimensionBound_of_zeroReference
    K (V := V) B
  refine ⟨n, ?_⟩
  intro S f c d hbool hc hpalette hconstant hd hdim
  rcases hd with rfl | hd
  · left
    exact hn S f c hbool hc hpalette hconstant hdim
  · right
    let f' := functionComplement K V f
    let c' := reflectedRealCoefficient K c
    have hbool' : IsBoolean K V f' := hbool.complement
    have hc' : IsCoefficientExpansion K V f' c' :=
      reflectedRealCoefficient_expansion K hc
    have hpalette' : ∀ q, c' q ∈ PlaneCoefficientPalette K R B := by
      intro q
      exact reflectedRealCoefficient_mem_palette K B (hpalette q)
    have hzero' : ∀ q : Point K V,
        memSubspace K V q S → c' q = 0 := by
      apply reflectedRealCoefficient_zero_on_subspace K c S
      intro q hq
      rw [hconstant q hq, hd]
    exact hn S f' c' hbool' hc' hpalette' hzero' hdim

/-- Ambient-uniform polarity-normalized dimension bound. -/
theorem exists_uniformOrientedGlobalFourValueDimensionBound
    {R : Type*} [AddCommGroup R] [Module K R]
    [Fintype (Point K R)] [Fintype (Grassmannian K R 2)]
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (V : Type*) [AddCommGroup V] [Module K V]
        [FiniteDimensional K V] [Fintype (Point K V)]
        (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ)
        (d : ℝ),
        IsBoolean K V f → IsCoefficientExpansion K V f c →
        (∀ q, c q ∈ PlaneCoefficientPalette K R B) →
        (∀ q : Point K V, memSubspace K V q S → c q = d) →
        (d = 0 ∨ d = 1 / ((Nat.card K : ℝ) + 1)) →
        n + 1 ≤ Module.finrank K S →
        (∀ q : Point K V, InRealFourValues K (c q)) ∨
          ∀ q : Point K V,
            InRealFourValues K (reflectedRealCoefficient K c q) := by
  classical
  obtain ⟨n, hn⟩ :=
    exists_uniformGlobalFourValueDimensionBound_of_zeroReference K B
  refine ⟨n, ?_⟩
  intro V _ _ _ _ S f c d hbool hc hpalette hconstant hd hdim
  rcases hd with rfl | hd
  · left
    exact hn V S f c hbool hc hpalette hconstant hdim
  · right
    let f' := functionComplement K V f
    let c' := reflectedRealCoefficient K c
    have hbool' : IsBoolean K V f' := hbool.complement
    have hc' : IsCoefficientExpansion K V f' c' :=
      reflectedRealCoefficient_expansion K hc
    have hpalette' : ∀ q, c' q ∈ PlaneCoefficientPalette K R B := by
      intro q
      exact reflectedRealCoefficient_mem_palette K B (hpalette q)
    have hzero' : ∀ q : Point K V,
        memSubspace K V q S → c' q = 0 := by
      apply reflectedRealCoefficient_zero_on_subspace K c S
      intro q hq
      rw [hconstant q hq, hd]
    exact hn V S f' c' hbool' hc' hpalette' hzero' hdim

/-- Eventual global four-value theorem in coordinate spaces.  Starting only
from a Boolean line function and one of its point-coefficient expansions,
projective Ramsey first supplies a sufficiently large homogeneous reference
subspace.  The affine-Ramsey argument then gives the standard four-value
conclusion, up to Boolean-complement polarity. -/
theorem exists_eventualOrientedGlobalFourValues :
    ∃ N : ℕ,
      4 ≤ N ∧
        letI := fintypePointOfFinite K (Fin N → K)
        ∀ (f : Grassmannian K (Fin N → K) 2 → ℝ)
          (c : Point K (Fin N → K) → ℝ),
          IsBoolean K (Fin N → K) f →
          IsCoefficientExpansion K (Fin N → K) f c →
          (∀ q, InRealFourValues K (c q)) ∨
            ∀ q, InRealFourValues K (reflectedRealCoefficient K c q) := by
  classical
  let U₃ := Fin 3 → K
  letI : Fintype (Point K U₃) := fintypePointOfFinite K U₃
  letI : Fintype (Grassmannian K U₃ 2) :=
    fintypeGrassmannianOfFinite K U₃ 2
  let B := ProjectivePlaneGeometry.planeIncidenceBasis K U₃
    (Module.finrank_fin_fun K)
  obtain ⟨a, ha⟩ := exists_uniformOrientedGlobalFourValueDimensionBound
    K B
  let m := max (a + 1) 4
  have hm : 2 ≤ m := by
    dsimp [m]
    omega
  obtain ⟨N, hN⟩ :=
    HomogeneousReference.exists_homogeneousReferenceSubspace K m hm
  letI : Fintype (Point K (Fin N → K)) :=
    fintypePointOfFinite K (Fin N → K)
  have h3N : 4 ≤ N := by
    obtain ⟨W, _d, hW, _hconstant, _hd⟩ :=
      hN (fun _ => 0) (fun _ => 0) (fun _ => Or.inl rfl) (by
        intro L
        simp)
    have hle := Submodule.finrank_le W
    rw [hW, Module.finrank_fin_fun K] at hle
    exact (le_max_right (a + 1) 4).trans hle
  refine ⟨N, ?_, ?_⟩
  · exact h3N
  intro f c hbool hc
  obtain ⟨W, d, hW, hconstant, hd⟩ := hN f c hbool hc
  have hmN : m ≤ N := by
    have hle := Submodule.finrank_le W
    rw [hW, Module.finrank_fin_fun K] at hle
    exact hle
  have h3N : 3 ≤ Module.finrank K (Fin N → K) := by
    rw [Module.finrank_fin_fun K]
    exact (show 3 ≤ 4 by omega).trans
      ((le_max_right (a + 1) 4).trans hmN)
  have hpalette : ∀ q : Point K (Fin N → K),
      c q ∈ PlaneCoefficientPalette K U₃ B := by
    exact PlanePaletteTransport.all_coefficients_mem_standardPlanePalette
      K h3N hbool hc
  have hdim : a + 1 ≤ Module.finrank K W := by
    rw [hW]
    exact le_max_left (a + 1) 4
  exact ha (Fin N → K) W f c d hbool hc hpalette hconstant hd hdim

end GrassmannDegreeOne.GeneralQ
