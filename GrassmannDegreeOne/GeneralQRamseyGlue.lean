import GrassmannDegreeOne.ProjectivePlaneDesign
import GrassmannDegreeOne.ProjectiveRamseyPigeonhole

/-!
# Unconditional general-field coefficient Ramsey step

The plane-quantization module states its final homogeneous-subspace theorem
with two abstract inputs: a projective-plane incidence basis and projective
Ramsey.  Both inputs have now been constructed.  This module composes them so
later classification arguments need only choose a three-dimensional reference
space and verify that their ambient coefficients lie in its finite palette.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (U : Type*) [AddCommGroup U] [Module K U]

/-- A finite underlying vector space has only finitely many subspaces of any
fixed dimension. -/
noncomputable def fintypeGrassmannianOfFinite
    (M : Type*) [AddCommGroup M] [Module K M] [Finite M] (k : ℕ) :
    Fintype (Grassmannian K M k) := by
  letI : Finite (Submodule K M) :=
    Finite.of_injective (fun S : Submodule K M ↦ (S : Set M))
      SetLike.coe_injective
  letI : Finite (Grassmannian K M k) :=
    Finite.of_injective (fun W : Grassmannian K M k ↦ W.1)
      Subtype.val_injective
  exact Fintype.ofFinite _

/-- Projective points are finite when the underlying vector space is finite. -/
noncomputable def fintypePointOfFinite
    (M : Type*) [AddCommGroup M] [Module K M] [Finite M] :
    Fintype (Point K M) := by
  letI : Finite (Submodule K M) :=
    Finite.of_injective (fun S : Submodule K M ↦ (S : Set M))
      SetLike.coe_injective
  letI : Finite (Point K M) :=
    Finite.of_injective (fun p : Point K M ↦ p.submodule)
      Projectivization.submodule_injective
  exact Fintype.ofFinite _

/-- Every finite-field projective-point coloring has the monochromatic
subspaces needed by plane coefficient quantization. -/
theorem projectiveRamseyStatement : ProjectiveRamsey.Statement K :=
  ProjectiveRamseyFromAffine.projectiveRamsey K

/-- Plane incidence and projective Ramsey together give a monochromatic
subspace for every coefficient function valued in the canonical finite plane
palette.  No Ramsey or incidence-design hypothesis remains. -/
theorem exists_coefficientMonochromaticSubspace_of_finrank_three
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hdim : Module.finrank K U = 3) (m : ℕ) :
    let B := ProjectivePlaneGeometry.planeIncidenceBasis K U hdim
    ∃ n : ℕ, ∀ (c : Point K (Fin n → K) → ℝ)
      (hc : ∀ p, c p ∈ PlaneCoefficientPalette K U B),
      ∃ W : Submodule K (Fin n → K), Module.finrank K W = m ∧
        ∀ p q : Point K (Fin n → K),
          p.submodule ≤ W → q.submodule ≤ W → c p = c q := by
  let B := ProjectivePlaneGeometry.planeIncidenceBasis K U hdim
  exact exists_coefficientMonochromaticSubspace K U
    (projectiveRamseyStatement K) B m

/-- Coordinate specialization with the reference plane fixed to `K³`.  The
only hypothesis consumed by the conclusion is membership in one explicit
finite palette; all geometric and Ramsey inputs are discharged internally. -/
theorem exists_coefficientMonochromaticSubspace_standardPlane (m : ℕ) :
    letI := Fintype.ofFinite K
    let U3 := Fin 3 → K
    letI := fintypePointOfFinite K U3
    letI := fintypeGrassmannianOfFinite K U3 2
    let B := ProjectivePlaneGeometry.planeIncidenceBasis K U3
      (Module.finrank_fin_fun K)
    ∃ n : ℕ, ∀ (c : Point K (Fin n → K) → ℝ)
      (hc : ∀ p, c p ∈ PlaneCoefficientPalette K U3 B),
      ∃ W : Submodule K (Fin n → K), Module.finrank K W = m ∧
        ∀ p q : Point K (Fin n → K),
          p.submodule ≤ W → q.submodule ≤ W → c p = c q := by
  dsimp only
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype (Point K (Fin 3 → K)) :=
    fintypePointOfFinite K (Fin 3 → K)
  letI : Fintype (Grassmannian K (Fin 3 → K) 2) :=
    fintypeGrassmannianOfFinite K (Fin 3 → K) 2
  exact exists_coefficientMonochromaticSubspace_of_finrank_three K
    (Fin 3 → K) (Module.finrank_fin_fun K) m

end GrassmannDegreeOne.GeneralQ
