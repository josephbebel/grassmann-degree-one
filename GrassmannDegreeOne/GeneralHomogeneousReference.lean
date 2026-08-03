import GrassmannDegreeOne.GeneralPlanePaletteTransport
import GrassmannDegreeOne.GeneralQRamseyGlue
import GrassmannDegreeOne.HomogeneousCoefficientValue

/-!
# A homogeneous reference subspace over an arbitrary finite field

This file composes plane coefficient quantization, projective Ramsey, and the
Boolean line-value calculation.  For every requested dimension at least two,
a sufficiently large coordinate space has a reference subspace on which all
coefficients agree, and their common value is forced to be either `0` or
`1 / (q + 1)`.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]

namespace HomogeneousReference

/-- There is a concrete element of the standard three-plane palette. -/
private theorem standardPlanePalette_nonempty
    [Fintype (Point K (Fin 3 → K))]
    [Fintype (Grassmannian K (Fin 3 → K) 2)] :
    Nonempty
      (PlaneCoefficientPalette K (Fin 3 → K)
        (ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
          (Module.finrank_fin_fun K))) := by
  classical
  let B := ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
    (Module.finrank_fin_fun K)
  let v₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  have hv₀ : v₀ ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero (0 : Fin 3)
    simp [v₀] at hcoord
  let p₀ : Point K (Fin 3 → K) := Projectivization.mk K v₀ hv₀
  let b₀ : Grassmannian K (Fin 3 → K) 2 → Bool := fun _ ↦ false
  let x := PlaneIncidenceBasis.coefficient K (Fin 3 → K) B
    (realBooleanPlaneValue K (Fin 3 → K) b₀) p₀
  exact ⟨⟨x, ⟨(b₀, p₀), rfl⟩⟩⟩

/-- The Ramsey dimension returned for target `r` is at least `r`.  This is
extracted by applying the coefficient Ramsey theorem to a constant function
whose value is any element of the nonempty standard palette. -/
private theorem ramseyDimension_ge_target
    [Fintype (Point K (Fin 3 → K))]
    [Fintype (Grassmannian K (Fin 3 → K) 2)]
    {r n : ℕ}
    (hn : ∀ (c : Point K (Fin n → K) → ℝ)
      (_ : ∀ p, c p ∈ PlaneCoefficientPalette K (Fin 3 → K)
        (ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
          (Module.finrank_fin_fun K))),
      ∃ W : Submodule K (Fin n → K), Module.finrank K W = r ∧
        ∀ p q : Point K (Fin n → K),
          p.submodule ≤ W → q.submodule ≤ W → c p = c q) :
    r ≤ n := by
  classical
  let z := Classical.choice (standardPlanePalette_nonempty K)
  let c₀ : Point K (Fin n → K) → ℝ := fun _ ↦ z.1
  have hc₀ : ∀ p, c₀ p ∈
      PlaneCoefficientPalette K (Fin 3 → K)
        (ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
          (Module.finrank_fin_fun K)) := fun _ ↦ z.2
  obtain ⟨W, hW, _⟩ := hn c₀ hc₀
  have hle := Submodule.finrank_le W
  rw [hW, Module.finrank_fin_fun K] at hle
  exact hle

/-- Main composition theorem.  For every `m ≥ 2`, in one sufficiently large
coordinate space every Boolean line function with a specified point
coefficient expansion has an `m`-dimensional subspace on which the
coefficients have a common value `d`, necessarily `0` or `1/(q+1)`.

Ramsey is asked for `max m 3` dimensions.  The extra three-dimensional buffer
is used only to justify transport of every ambient coefficient into the
standard plane palette; an `m`-subspace is then selected inside the resulting
homogeneous space. -/
theorem exists_homogeneousReferenceSubspace (m : ℕ) (hm : 2 ≤ m) :
    ∃ n : ℕ,
      letI := fintypePointOfFinite K (Fin n → K)
      ∀ (f : Grassmannian K (Fin n → K) 2 → ℝ)
      (c : Point K (Fin n → K) → ℝ),
      IsBoolean K (Fin n → K) f →
      IsCoefficientExpansion K (Fin n → K) f c →
      ∃ W : Submodule K (Fin n → K), ∃ d : ℝ,
        Module.finrank K W = m ∧
        (∀ p : Point K (Fin n → K), p.submodule ≤ W → c p = d) ∧
        (d = 0 ∨ d = 1 / ((Nat.card K : ℝ) + 1)) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let U3 := Fin 3 → K
  letI : Fintype (Point K U3) := fintypePointOfFinite K U3
  letI : Fintype (Grassmannian K U3 2) :=
    fintypeGrassmannianOfFinite K U3 2
  let r := max m 3
  obtain ⟨n, hn⟩ := exists_coefficientMonochromaticSubspace_standardPlane K r
  have hrn : r ≤ n := ramseyDimension_ge_target K hn
  have h3n : 3 ≤ n := (le_max_right m 3).trans hrn
  refine ⟨n, fun f c hbool hc ↦ ?_⟩
  letI : Fintype (Point K (Fin n → K)) :=
    fintypePointOfFinite K (Fin n → K)
  have hpalette : ∀ p : Point K (Fin n → K),
      c p ∈ PlaneCoefficientPalette K U3
        (ProjectivePlaneGeometry.planeIncidenceBasis K U3
          (Module.finrank_fin_fun K)) := by
    apply PlanePaletteTransport.all_coefficients_mem_standardPlanePalette K
    · simpa [Module.finrank_fin_fun K] using h3n
    · exact hbool
    · exact hc
  obtain ⟨Wbig, hWbig, hmono⟩ := hn c hpalette
  have hmBig : m ≤ Module.finrank K Wbig := by
    rw [hWbig]
    exact le_max_left m 3
  obtain ⟨D, hD⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K Wbig m hmBig
  let W : Submodule K (Fin n → K) := D.map Wbig.subtype
  have hW : Module.finrank K W = m :=
    (Submodule.finrank_map_subtype_eq Wbig D).trans hD
  have hWle : W ≤ Wbig := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  obtain ⟨p₀, hp₀⟩ :=
    GrassmannGraph.everySubspaceHasPoint_of_pos K (Fin n → K)
      (show 0 < m by omega) (⟨W, hW⟩ : Grassmannian K (Fin n → K) m)
  let d := c p₀
  have hconstant : ∀ p : Point K (Fin n → K),
      p.submodule ≤ W → c p = d := by
    intro p hp
    exact hmono p p₀ (hp.trans hWle) (hp₀.trans hWle)
  have hvalue : d = 0 ∨ d = 1 / ((Nat.card K : ℝ) + 1) := by
    exact homogeneousCoefficient_eq_zero_or_inv K (Fin n → K)
      hbool hc W (by rw [hW]; exact hm) d hconstant
  exact ⟨W, d, hW, hconstant, hvalue⟩

/-- Pointwise form of the conclusion: every coefficient supported on the
homogeneous reference subspace is itself one of the two allowed values. -/
theorem exists_referenceSubspace_coefficients_zero_or_inv
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ n : ℕ,
      letI := fintypePointOfFinite K (Fin n → K)
      ∀ (f : Grassmannian K (Fin n → K) 2 → ℝ)
      (c : Point K (Fin n → K) → ℝ),
      IsBoolean K (Fin n → K) f →
      IsCoefficientExpansion K (Fin n → K) f c →
      ∃ W : Submodule K (Fin n → K),
        Module.finrank K W = m ∧
        ∀ p : Point K (Fin n → K), p.submodule ≤ W →
          c p = 0 ∨ c p = 1 / ((Nat.card K : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_homogeneousReferenceSubspace K m hm
  refine ⟨n, fun f c hbool hc ↦ ?_⟩
  obtain ⟨W, d, hW, hconstant, hd⟩ := hn f c hbool hc
  refine ⟨W, hW, fun p hp ↦ ?_⟩
  rw [hconstant p hp]
  exact hd

end HomogeneousReference

end GrassmannDegreeOne.GeneralQ
