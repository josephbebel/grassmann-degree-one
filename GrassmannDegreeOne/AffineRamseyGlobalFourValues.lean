import GrassmannDegreeOne.PrescribedPointAffineIsolation

/-! # Global four-value membership from the complete affine chart -/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

universe uK

variable (K : Type uK) [Field K] [Finite K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {R : Type*} [AddCommGroup R] [Module K R]
variable [Fintype (Point K R)] [Fintype (Grassmannian K R 2)]

/-- Initial linear chart data of rank `n` together with one transverse
direction. -/
structure InitialReferenceChart (n : ℕ) (S : Submodule K V) where
  E : (Fin n → K) →ₗ[K] S
  u : S
  injective : Function.Injective E
  transverse : u ∉ LinearMap.range E

/-- A reference space of dimension at least `n+1` contains the required
rank-`n` chart and a transverse direction. -/
noncomputable def initialReferenceChart_of_finrank
    [FiniteDimensional K V] (n : ℕ) (S : Submodule K V)
    (hS : n + 1 ≤ Module.finrank K S) : InitialReferenceChart K n S := by
  have hWexists :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K S n (by omega)
  let W := Classical.choose hWexists
  have hWdim : Module.finrank K W = n := Classical.choose_spec hWexists
  let e : (Fin n → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, hWdim])
  let E : (Fin n → K) →ₗ[K] S := W.subtype.comp e.toLinearMap
  have hWne : W ≠ ⊤ := by
    intro htop
    have : n = Module.finrank K S := by
      rw [← hWdim, htop, finrank_top]
    omega
  have hWlt : W < (⊤ : Submodule K S) := lt_top_iff_ne_top.mpr hWne
  have huexists := SetLike.exists_of_lt hWlt
  let u := Classical.choose huexists
  have huW : u ∉ W := (Classical.choose_spec huexists).2
  refine
    { E := E
      u := u
      injective := W.injective_subtype.comp e.injective
      transverse := ?_ }
  intro huRange
  rcases huRange with ⟨x, hx⟩
  apply huW
  change u ∈ W
  rw [← hx]
  exact (e x).property

/-- Direct prescribed-vector composition of the complete `r=1` Ramsey chart
with the three-line isolation argument. -/
theorem exists_prescribedAffineFlatIsolationBound
    [Fintype (Point K V)]
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (X : Type uK) [AddCommGroup X] [Module K X]
        [FiniteDimensional K X]
        (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ)
        (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
        (hpalette : ∀ q, c q ∈ PlaneCoefficientPalette K R B)
        (hSzero : ∀ q : Point K V,
          memSubspace K V q S → c q = 0)
        (p : V) (hp : p ∉ S)
        (E : X →ₗ[K] S) (u : S),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        Nonempty (AffineFlatIsolationWitness K V c
          (Projectivization.mk K p (fun h ↦ hp (h.symm ▸ S.zero_mem)))) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hn⟩ := exists_completeCoefficientAffineChart
    K (V := V) B 1
  refine ⟨n, ?_⟩
  intro X _ _ _ S f c hbool hc hpalette hSzero p hp E u hnX hE hu
  obtain ⟨E₀, t, u₀, hE₀, hu₀, hzeroLayer, hnonzeroLayers⟩ :=
    hn X S c hpalette p hp E u hnX hE hu
  let D : CompleteCoefficientAffineChartOneData K S p hp c :=
    { E₀ := E₀
      t := t
      u₀ := u₀
      injective := hE₀
      transverse := hu₀
      zeroLayer := hzeroLayer
      nonzeroLayers := hnonzeroLayers }
  exact ⟨D.prescribedIsolationWitness K hbool hc S p hp hSzero⟩

/-- With one sufficiently large initial chart inside the zero reference
space, every coefficient is in the standard four-value palette.  Points in
`S` are already zero; points outside `S` use the prescribed-target witness. -/
theorem exists_globalFourValueBound_of_zeroReference
    [Fintype (Point K V)]
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (X : Type uK) [AddCommGroup X] [Module K X]
        [FiniteDimensional K X]
        (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ)
        (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
        (hpalette : ∀ q, c q ∈ PlaneCoefficientPalette K R B)
        (hSzero : ∀ q : Point K V,
          memSubspace K V q S → c q = 0)
        (E : X →ₗ[K] S) (u : S),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        ∀ q : Point K V,
          c q = 0 ∨ c q = 1 ∨
            c q = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
            c q = 1 / (Nat.card K : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_prescribedAffineFlatIsolationBound
    K (V := V) B
  refine ⟨n, ?_⟩
  intro X _ _ _ S f c hbool hc hpalette hSzero E u hnX hE hu q
  by_cases hqS : memSubspace K V q S
  · exact Or.inl (hSzero q hqS)
  · have hrep : q.rep ∉ S := by
      intro hmem
      apply hqS
      change q.submodule ≤ S
      rw [Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem]
      exact hmem
    obtain ⟨hw⟩ := hn X S f c hbool hc hpalette hSzero q.rep hrep
      E u hnX hE hu
    have hwq : AffineFlatIsolationWitness K V c q := by
      simpa using hw
    exact coefficient_mem_fourValues_of_hasIsolatingLine
      K V hbool hc q hwq.hasIsolatingLine

/-- Dimension-only form: `n+1` dimensions in the zero reference space are
exactly enough to create the initial rank-`n` chart and its transverse
direction. -/
theorem exists_globalFourValueDimensionBound_of_zeroReference
    [FiniteDimensional K V] [Fintype (Point K V)]
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ),
        IsBoolean K V f → IsCoefficientExpansion K V f c →
        (∀ q, c q ∈ PlaneCoefficientPalette K R B) →
        (∀ q : Point K V, memSubspace K V q S → c q = 0) →
        n + 1 ≤ Module.finrank K S →
        ∀ q : Point K V,
          c q = 0 ∨ c q = 1 ∨
            c q = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
            c q = 1 / (Nat.card K : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_globalFourValueBound_of_zeroReference
    K (V := V) B
  refine ⟨n, ?_⟩
  intro S f c hbool hc hpalette hSzero hdim
  let D := initialReferenceChart_of_finrank K n S hdim
  apply hn (Fin n → K) S f c hbool hc hpalette hSzero D.E D.u
  · rw [Module.finrank_fin_fun]
  · exact D.injective
  · exact D.transverse

/-- Ambient-uniform form of the dimension bound.  The Ramsey number depends
only on the finite coefficient palette, not on the space carrying the
coefficient expansion. -/
theorem exists_uniformGlobalFourValueDimensionBound_of_zeroReference
    (B : PlaneIncidenceBasis K R) :
    ∃ n : ℕ,
      ∀ (V : Type*) [AddCommGroup V] [Module K V]
        [FiniteDimensional K V] [Fintype (Point K V)]
        (S : Submodule K V)
        (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ),
        IsBoolean K V f → IsCoefficientExpansion K V f c →
        (∀ q, c q ∈ PlaneCoefficientPalette K R B) →
        (∀ q : Point K V, memSubspace K V q S → c q = 0) →
        n + 1 ≤ Module.finrank K S →
        ∀ q : Point K V,
          c q = 0 ∨ c q = 1 ∨
            c q = -(((Nat.card K : ℝ) - 1) / (Nat.card K : ℝ)) ∨
            c q = 1 / (Nat.card K : ℝ) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hn⟩ := exists_completeCoefficientAffineChart_uniform K B 1
  refine ⟨n, ?_⟩
  intro V _ _ _ _ S f c hbool hc hpalette hSzero hdim q
  by_cases hqS : memSubspace K V q S
  · exact Or.inl (hSzero q hqS)
  · have hrep : q.rep ∉ S := by
      intro hmem
      apply hqS
      change q.submodule ≤ S
      rw [Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem]
      exact hmem
    let D := initialReferenceChart_of_finrank K n S hdim
    obtain ⟨E₀, t, u₀, hE₀, hu₀, hzeroLayer, hnonzeroLayers⟩ :=
      hn V (Fin n → K) S c hpalette q.rep hrep D.E D.u
        (by rw [Module.finrank_fin_fun]) D.injective D.transverse
    let C : CompleteCoefficientAffineChartOneData K S q.rep hrep c :=
      { E₀ := E₀
        t := t
        u₀ := u₀
        injective := hE₀
        transverse := hu₀
        zeroLayer := hzeroLayer
        nonzeroLayers := hnonzeroLayers }
    have hw : AffineFlatIsolationWitness K V c q := by
      simpa using C.prescribedIsolationWitness K hbool hc S q.rep hrep hSzero
    exact coefficient_mem_fourValues_of_hasIsolatingLine
      K V hbool hc q hw.hasIsolatingLine

end GrassmannDegreeOne.GeneralQ
