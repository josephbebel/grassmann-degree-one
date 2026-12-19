import GrassmannDegreeOne.AffineRamseyZeroLayer
import GrassmannDegreeOne.CoefficientAffineRamsey

/-!
# The complete affine-Ramsey coefficient chart

This module adds the final zero-layer refinement to the nonzero-layer chart
constructed in `CoefficientAffineRamsey`.  Its conclusion is the direct
formal analogue of the two homogeneity clauses in the paper's Ramsey
conclusion lemma.  Only their conversion into explicit projective lines and
line sums remains geometric.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

universe uK

variable (K : Type uK) [Field K] [Finite K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {R : Type*} [AddCommGroup R] [Module K R]
variable [Fintype (Point K R)] [Fintype (Grassmannian K R 2)]

/-- The affine-Ramsey conclusion for a quantized coefficient coloring.

The zero layer is the affine space `b + range L`.  For `α ≠ 0`, coefficients
are constant on `range L + K b + α u`.  All these vectors are interpreted in
the projective affine chart `z ↦ [z+p]`. -/
theorem exists_completeCoefficientAffineChart_uniform
    (B : PlaneIncidenceBasis K R) (r : ℕ) :
    ∃ n : ℕ,
      ∀ (V : Type*) [AddCommGroup V] [Module K V]
        (X : Type uK) [AddCommGroup X] [Module K X]
        [FiniteDimensional K X]
        (S : Submodule K V)
        (c : Point K V → ℝ)
        (hpalette : ∀ q, c q ∈ PlaneCoefficientPalette K R B)
        (p : V) (hp : p ∉ S)
        (E : X →ₗ[K] S) (u : S),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        ∃ (E₀ : (Fin r → K) →ₗ[K] S) (t u₀ : S),
          Function.Injective E₀ ∧
          u₀ ∉ LinearMap.range E₀ ∧
          (∀ x y : Fin r → K,
            c (coefficientChartPoint K S p hp (t + E₀ x)) =
              c (coefficientChartPoint K S p hp (t + E₀ y))) ∧
          ∀ α : K, α ≠ 0 →
            ∀ (x y : Fin r → K) (β γ : K),
              c (coefficientChartPoint K S p hp
                (E₀ x + β • t + α • u₀)) =
              c (coefficientChartPoint K S p hp
                (E₀ y + γ • t + α • u₀)) := by
  let palette := PlaneCoefficientPalette K R B
  let colorType := Fin (Nat.card palette + 1)
  obtain ⟨zeroBound, hzeroBound⟩ :=
    exists_zeroLayer_refinement K colorType r
  obtain ⟨n, hn⟩ := exists_refinement_for_layerList
    K colorType zeroBound (nonzeroScalarList K)
  refine ⟨n, ?_⟩
  intro V _ _ X _ _ _ S c hpalette p hp E u hnX hE hu
  let chartCoefficient₁ : S → ℝ :=
    fun z => c (coefficientChartPoint K S p hp z)
  have hchartPalette₁ : ∀ z, chartCoefficient₁ z ∈
      PlaneCoefficientPalette K R B := by
    intro z
    exact hpalette _
  let chartColor₁ : S → colorType :=
    planePaletteColor K R B chartCoefficient₁ hchartPalette₁
  obtain ⟨E₁, u₁, hE₁, hu₁, hnonzeroCoefficient⟩ :=
    hn X S chartColor₁ E u (∅ : Set K) hnX hE hu
      (by simp) (fun a ha => (mem_nonzeroScalarList_iff K a).mp ha)
  have hnonzeroCoefficient' : ∀ α : K, α ≠ 0 →
      ∀ x y : Fin zeroBound → K,
        c (coefficientChartPoint K S p hp (E₁ x + α • u₁)) =
          c (coefficientChartPoint K S p hp (E₁ y + α • u₁)) := by
    intro α hα x y
    obtain ⟨layerColor, hlayer⟩ := hnonzeroCoefficient α
      (Or.inr ((mem_nonzeroScalarList_iff K α).mpr hα))
    exact (planePaletteColor_eq_iff K R B chartCoefficient₁
      hchartPalette₁ _ _).mp ((hlayer x).trans (hlayer y).symm)
  let chartCoefficient : S → ℝ :=
    fun z => c (coefficientChartPoint K S p hp z)
  have hchartPalette : ∀ z, chartCoefficient z ∈
      PlaneCoefficientPalette K R B := by
    intro z
    exact hpalette _
  let chartColor : S → colorType :=
    planePaletteColor K R B chartCoefficient hchartPalette
  have hnonzeroColor : ∀ α : K, α ≠ 0 →
      IsMonochromaticLayer K chartColor E₁ u₁ α := by
    intro α hα
    refine ⟨chartColor (E₁ 0 + α • u₁), ?_⟩
    intro x
    apply (planePaletteColor_eq_iff K R B chartCoefficient hchartPalette
      (E₁ x + α • u₁) (E₁ 0 + α • u₁)).2
    exact hnonzeroCoefficient' α hα x 0
  have hdimension : zeroBound ≤
      Module.finrank K (Fin zeroBound → K) := by
    rw [Module.finrank_fin_fun]
  obtain ⟨b, L, hL, huL, hzeroColor, hnonzeroColor'⟩ :=
    hzeroBound (Fin zeroBound → K) S chartColor E₁ u₁
      hdimension hE₁ hu₁ hnonzeroColor
  let E₀ : (Fin r → K) →ₗ[K] S := E₁.comp L
  let t : S := E₁ b
  refine ⟨E₀, t, u₁, hE₁.comp hL, huL, ?_, ?_⟩
  · obtain ⟨zeroColor, hzero⟩ := hzeroColor
    intro x y
    apply (planePaletteColor_eq_iff K R B chartCoefficient hchartPalette
      (t + E₀ x) (t + E₀ y)).1
    have hx := hzero x
    have hy := hzero y
    change chartColor (E₁ (b + L x)) = zeroColor at hx
    change chartColor (E₁ (b + L y)) = zeroColor at hy
    simpa only [t, E₀, LinearMap.comp_apply, map_add] using hx.trans hy.symm
  · intro α hα x y β γ
    obtain ⟨layerColor, hlayer⟩ := hnonzeroColor' α hα
    apply (planePaletteColor_eq_iff K R B chartCoefficient hchartPalette
      (E₀ x + β • t + α • u₁)
      (E₀ y + γ • t + α • u₁)).1
    have hx := hlayer x β
    have hy := hlayer y γ
    simpa only [E₀, t, LinearMap.comp_apply, map_add, map_smul] using hx.trans hy.symm

/-- Backward-compatible ambient-specialized form. -/
theorem exists_completeCoefficientAffineChart
    (B : PlaneIncidenceBasis K R) (r : ℕ) :
    ∃ n : ℕ,
      ∀ (X : Type uK) [AddCommGroup X] [Module K X]
        [FiniteDimensional K X]
        (S : Submodule K V)
        (c : Point K V → ℝ)
        (hpalette : ∀ q, c q ∈ PlaneCoefficientPalette K R B)
        (p : V) (hp : p ∉ S)
        (E : X →ₗ[K] S) (u : S),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        ∃ (E₀ : (Fin r → K) →ₗ[K] S) (t u₀ : S),
          Function.Injective E₀ ∧
          u₀ ∉ LinearMap.range E₀ ∧
          (∀ x y : Fin r → K,
            c (coefficientChartPoint K S p hp (t + E₀ x)) =
              c (coefficientChartPoint K S p hp (t + E₀ y))) ∧
          ∀ α : K, α ≠ 0 →
            ∀ (x y : Fin r → K) (β γ : K),
              c (coefficientChartPoint K S p hp
                (E₀ x + β • t + α • u₀)) =
              c (coefficientChartPoint K S p hp
                (E₀ y + γ • t + α • u₀)) := by
  obtain ⟨n, hn⟩ := exists_completeCoefficientAffineChart_uniform K B r
  exact ⟨n, hn V⟩

end GrassmannDegreeOne.GeneralQ
