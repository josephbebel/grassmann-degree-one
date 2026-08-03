import GrassmannDegreeOne.GrassmannConnectivity
import GrassmannDegreeOne.GrassmannLinearEquivTransport
import GrassmannDegreeOne.ProjectivePlaneDesign

/-!
# Transporting plane coefficient palettes

The palette in `GeneralPlaneQuantization` is attached to one fixed
three-dimensional vector space.  This file shows that restrictions to all
ambient three-spaces use that same palette: transport a restriction to the
reference space, transport its specified coefficient expansion, and invoke
uniqueness of the reference-plane incidence expansion.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]

namespace PlanePaletteTransport

variable {M N : Type*}
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- A specified coefficient expansion transports along a linear equivalence,
with its coefficient vector reindexed by the induced projective-point
equivalence. -/
theorem isCoefficientExpansion_transport
    [Fintype (Point K M)] [Fintype (Point K N)]
    (e : M ≃ₗ[K] N) {k : ℕ}
    {g : Grassmannian K M k → ℝ} {c : Point K M → ℝ}
    (hc : IsCoefficientExpansion K M g c) :
    IsCoefficientExpansion K N
      (LinearEquivTransport.transportFunction K e g)
      (fun q ↦ c ((projectivizationLinearEquiv K e).symm q)) := by
  classical
  intro Y
  let pE := projectivizationLinearEquiv K e
  let X := (LinearEquivTransport.grassmannianEquiv K e k).symm Y
  calc
    LinearEquivTransport.transportFunction K e g Y = g X := rfl
    _ = ∑ p : Point K M, c p * pointIndicator K M p X := hc X
    _ = ∑ p : Point K M,
        c p * pointIndicator K N (pE p) Y := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← LinearEquivTransport.pointIndicator_transport K e p Y]
    _ = ∑ q : Point K N,
        c (pE.symm q) * pointIndicator K N q Y := by
      simpa [pE] using (pE.sum_comp (fun q ↦
        c (pE.symm q) * pointIndicator K N q Y))

/-- Membership in the canonical coefficient palette is invariant under a
linear equivalence of planes.  Only the target plane needs a chosen incidence
basis. -/
theorem coefficient_mem_palette_of_linearEquiv
    [Fintype (Point K M)] [Fintype (Point K N)]
    [Fintype (Grassmannian K N 2)]
    (B : PlaneIncidenceBasis K N) (e : M ≃ₗ[K] N)
    (g : Grassmannian K M 2 → ℝ) (c : Point K M → ℝ)
    (hg : IsBoolean K M g)
    (hc : IsCoefficientExpansion K M g c) (p : Point K M) :
    c p ∈ PlaneCoefficientPalette K N B := by
  let pE := projectivizationLinearEquiv K e
  have hg' : IsBoolean K N
      (LinearEquivTransport.transportFunction K e g) :=
    (LinearEquivTransport.transportFunction_isBoolean_iff K e g).2 hg
  have hc' : IsCoefficientExpansion K N
      (LinearEquivTransport.transportFunction K e g)
      (fun q ↦ c (pE.symm q)) := by
    simpa [pE] using isCoefficientExpansion_transport K e hc
  have hp := coefficient_mem_planeCoefficientPalette K N B
    (LinearEquivTransport.transportFunction K e g)
    (fun q ↦ c (pE.symm q)) hg' hc' (pE p)
  simpa [pE] using hp

variable {V U : Type*}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup U] [Module K U]

/-- Restrict an ambient expansion to a plane and transport that plane to the
fixed reference space.  Every coefficient at a point of the chosen plane
then belongs to the reference palette. -/
theorem ambientCoefficient_mem_referencePalette_of_plane
    [Fintype (Point K V)]
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (B : PlaneIncidenceBasis K U)
    (S : Submodule K V) [Fintype (Point K S)] (e : S ≃ₗ[K] U)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) (p : Point K S) :
    c (Restriction.includePoint S p) ∈
      PlaneCoefficientPalette K U B := by
  apply coefficient_mem_palette_of_linearEquiv K B e
    (Restriction.restrict S f)
    (fun q ↦ c (Restriction.includePoint S q))
    (Restriction.isBoolean_restrict S hbool)
    (IsCoefficientExpansion.restrict K S hc) p

/-- The precise geometric extension hypothesis needed to put all ambient
coefficients in one reference palette. -/
def HasReferencePlaneThroughEveryPoint : Prop :=
  ∀ p : Point K V, ∃ S : Submodule K V,
    Nonempty (S ≃ₗ[K] U) ∧ memSubspace K V p S

/-- An explicit reference-plane extension hypothesis is sufficient for
global palette membership. -/
theorem all_coefficients_mem_referencePalette_of_extensions
    [Fintype (Point K V)]
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (B : PlaneIncidenceBasis K U)
    (hext : HasReferencePlaneThroughEveryPoint (V := V) (U := U) K)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) :
    ∀ p : Point K V, c p ∈ PlaneCoefficientPalette K U B := by
  intro p
  obtain ⟨S, ⟨e⟩, hpS⟩ := hext p
  letI : Fintype (Point K S) :=
    Fintype.ofEquiv (Point K U)
      (projectivizationLinearEquiv K e).symm
  let q : Point K S :=
    (Restriction.pointEquivContained S).symm ⟨p, hpS⟩
  have hinclude : Restriction.includePoint S q = p :=
    congrArg Subtype.val
      ((Restriction.pointEquivContained S).apply_symm_apply ⟨p, hpS⟩)
  have hq := ambientCoefficient_mem_referencePalette_of_plane K B S e
    hbool hc q
  simpa [hinclude] using hq

/-- In a finite-dimensional ambient space, finrank at least three supplies
the extension hypothesis for every fixed three-dimensional reference
space. -/
theorem hasReferencePlaneThroughEveryPoint_of_finrank
    [FiniteDimensional K V]
    (hU : Module.finrank K U = 3)
    (hV : 3 ≤ Module.finrank K V) :
    HasReferencePlaneThroughEveryPoint (V := V) (U := U) K := by
  letI : FiniteDimensional K U :=
    FiniteDimensional.of_finrank_pos (by omega)
  intro p
  have hpdim : Module.finrank K p.submodule ≤ 3 := by
    rw [p.finrank_submodule]
    omega
  obtain ⟨S, hpS, hS⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional K V
      p.submodule 3 hpdim hV
  let e : S ≃ₗ[K] U :=
    LinearEquiv.ofFinrankEq S U (hS.trans hU.symm)
  exact ⟨S, ⟨e⟩, hpS⟩

/-- Main palette-transport theorem.  If the reference space has dimension
three and the finite-dimensional ambient space has dimension at least three,
then every coefficient of every Boolean line function with a specified
point-incidence expansion belongs to the one fixed reference palette. -/
theorem all_coefficients_mem_referencePalette
    [FiniteDimensional K V] [Fintype (Point K V)]
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hU : Module.finrank K U = 3)
    (hV : 3 ≤ Module.finrank K V)
    (B : PlaneIncidenceBasis K U)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) :
    ∀ p : Point K V, c p ∈ PlaneCoefficientPalette K U B :=
  all_coefficients_mem_referencePalette_of_extensions K B
    (hasReferencePlaneThroughEveryPoint_of_finrank K hU hV) hbool hc

/-- Since an incidence-basis certificate already records that the reference
space has finrank three, callers normally need to provide only the ambient
dimension bound. -/
theorem all_coefficients_mem_referencePalette_of_basis
    [FiniteDimensional K V] [Fintype (Point K V)]
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hV : 3 ≤ Module.finrank K V)
    (B : PlaneIncidenceBasis K U)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) :
    ∀ p : Point K V, c p ∈ PlaneCoefficientPalette K U B :=
  all_coefficients_mem_referencePalette K B.dimension hV B hbool hc

/-- Coordinate form used by the general-field Ramsey glue: all ambient
coefficients lie in the palette of the single standard plane `K³`. -/
theorem all_coefficients_mem_standardPlanePalette
    [FiniteDimensional K V] [Fintype (Point K V)]
    [Fintype (Point K (Fin 3 → K))]
    [Fintype (Grassmannian K (Fin 3 → K) 2)]
    (hV : 3 ≤ Module.finrank K V)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) :
    ∀ p : Point K V,
      c p ∈ PlaneCoefficientPalette K (Fin 3 → K)
        (ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
          (Module.finrank_fin_fun K)) := by
  exact all_coefficients_mem_referencePalette_of_basis K hV
    (ProjectivePlaneGeometry.planeIncidenceBasis K (Fin 3 → K)
      (Module.finrank_fin_fun K)) hbool hc

end PlanePaletteTransport

end GrassmannDegreeOne.GeneralQ
