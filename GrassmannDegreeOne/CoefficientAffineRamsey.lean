import GrassmannDegreeOne.AffineRamseyLayers
import GrassmannDegreeOne.GeneralPlaneQuantization

/-!
# Applying iterated affine Ramsey to coefficient colors

This file connects the abstract affine-layer induction to the finite palette
of quantized projective coefficients.  A vector `x` in a reference subspace
is colored by the coefficient of the projective point `[x + p]`, where `p`
is a fixed representative outside the reference subspace.

The output is a refined chart on which all nonzero scalar layers have
constant coefficient.  Converting this chart into the two explicit
projective lines used by coefficient isolation is left to the projective
geometry layer.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

universe uK

variable (K : Type uK) [Field K] [Finite K]

/-- A concrete list containing exactly the nonzero elements of a finite
field. -/
noncomputable def nonzeroScalarList : List K := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  exact ((Finset.univ.erase (0 : K)).toList)

theorem mem_nonzeroScalarList_iff (a : K) :
    a ∈ nonzeroScalarList K ↔ a ≠ 0 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  simp [nonzeroScalarList]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Translating a vector in `S` by a vector outside `S` cannot give zero. -/
theorem submodule_add_outside_ne_zero (S : Submodule K V)
    (p : V) (hp : p ∉ S) (x : S) : (x : V) + p ≠ 0 := by
  intro hzero
  apply hp
  have hpneg : p = -(x : V) := by
    calc
      p = ((x : V) + p) - x := by abel
      _ = -(x : V) := by rw [hzero]; simp
  rw [hpneg]
  exact S.neg_mem x.property

/-- The projective point in the affine chart of the complement of `S`. -/
noncomputable def coefficientChartPoint (S : Submodule K V)
    (p : V) (hp : p ∉ S) (x : S) : Point K V :=
  Projectivization.mk K ((x : V) + p)
    (submodule_add_outside_ne_zero K S p hp x)

variable {R : Type*} [AddCommGroup R] [Module K R]
variable [Fintype (Point K R)] [Fintype (Grassmannian K R 2)]

/-- Encode the coefficient coloring of an affine projective chart by the
finite reference-plane palette. -/
noncomputable def coefficientChartPaletteColor
    (B : PlaneIncidenceBasis K R)
    (c : Point K V → ℝ)
    (hpalette : ∀ q, c q ∈ PlaneCoefficientPalette K R B)
    (S : Submodule K V) (p : V) (hp : p ∉ S) :
    S → Fin (Nat.card (PlaneCoefficientPalette K R B) + 1) :=
  planePaletteColor K R B
    (fun x => c (coefficientChartPoint K S p hp x))
    (fun x => hpalette (coefficientChartPoint K S p hp x))

/-- Iterated affine Ramsey applied to the quantized coefficient coloring.

The input `E : X → S` and `u ∉ range E` are the initial reference chart and
its transverse direction.  The output refines `E` to dimension `r` and makes
every nonzero scalar layer coefficient-homogeneous. -/
theorem exists_coefficientMonochromaticNonzeroLayers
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
        ∃ (E' : (Fin r → K) →ₗ[K] S) (u' : S),
          Function.Injective E' ∧
          u' ∉ LinearMap.range E' ∧
          ∀ α : K, α ≠ 0 →
            ∀ x y : Fin r → K,
              c (coefficientChartPoint K S p hp (E' x + α • u')) =
                c (coefficientChartPoint K S p hp (E' y + α • u')) := by
  let palette := PlaneCoefficientPalette K R B
  let colorType := Fin (Nat.card palette + 1)
  obtain ⟨n, hn⟩ := exists_refinement_for_layerList
    K colorType r (nonzeroScalarList K)
  refine ⟨n, ?_⟩
  intro X _ _ _ S c hpalette p hp E u hnX hE hu
  let chartCoefficient : S → ℝ :=
    fun z => c (coefficientChartPoint K S p hp z)
  have hchartPalette : ∀ z, chartCoefficient z ∈
      PlaneCoefficientPalette K R B := by
    intro z
    exact hpalette _
  let chartColor : S → colorType :=
    planePaletteColor K R B chartCoefficient hchartPalette
  obtain ⟨E', u', hE', hu', hlayers⟩ :=
    hn X S chartColor E u (∅ : Set K) hnX hE hu
      (by simp) (fun a ha => (mem_nonzeroScalarList_iff K a).mp ha)
  refine ⟨E', u', hE', hu', ?_⟩
  intro α hα x y
  have hαmem : α ∈ nonzeroScalarList K :=
    (mem_nonzeroScalarList_iff K α).mpr hα
  obtain ⟨layerColor, hlayer⟩ :=
    hlayers α (Or.inr hαmem)
  have hcolor : chartColor (E' x + α • u') =
      chartColor (E' y + α • u') :=
    (hlayer x).trans (hlayer y).symm
  exact (planePaletteColor_eq_iff K R B chartCoefficient hchartPalette
    (E' x + α • u') (E' y + α • u')).mp hcolor

end GrassmannDegreeOne.GeneralQ
