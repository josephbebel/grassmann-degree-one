import Mathlib.Combinatorics.HalesJewett
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine Ramsey theorem

We derive the finite affine-space Ramsey theorem from mathlib's multidimensional
Hales--Jewett theorem.  The intermediate result is slightly more informative:
the monochromatic affine subspace is exhibited by an injective affine
parametrization.
-/

namespace GrassmannDegreeOne

open Function

namespace HalesJewett

variable {𝔽 η ι : Type*} [Field 𝔽]

/-- The fixed part of the affine parametrization associated to a combinatorial
subspace. -/
def basePoint (l : Combinatorics.Subspace η 𝔽 ι) : ι → 𝔽 :=
  fun i => (l.idxFun i).elim id (fun _ => 0)

/-- The linear part of the affine parametrization associated to a
combinatorial subspace. -/
def directionMap (l : Combinatorics.Subspace η 𝔽 ι) :
    (η → 𝔽) →ₗ[𝔽] (ι → 𝔽) :=
  LinearMap.pi fun i =>
    (l.idxFun i).elim (fun _ => 0) fun e => LinearMap.proj e

@[simp]
theorem apply_eq_basePoint_add_directionMap
    (l : Combinatorics.Subspace η 𝔽 ι) (x : η → 𝔽) (i : ι) :
    l x i = basePoint l i + directionMap l x i := by
  cases hi : l.idxFun i <;>
    simp [Combinatorics.Subspace.coe_apply, basePoint, directionMap, hi]

/-- The wildcard part of a proper combinatorial subspace has full dimension. -/
theorem directionMap_injective (l : Combinatorics.Subspace η 𝔽 ι) :
    Function.Injective (directionMap l) := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := l.proper e
  simpa [directionMap, hi] using congrFun hxy i

end HalesJewett

/-- A parametrized form of affine Ramsey.  For every finite field, finite color
type, and finite direction type, some finite-dimensional coordinate space
contains a monochromatic affine copy of the full function space `η → 𝔽`.

The affine copy is given explicitly as `x ↦ b + L x`, where `L` is injective.
-/
theorem exists_monochromatic_affine_embedding
    (𝔽 κ η : Type*) [Field 𝔽] [Finite 𝔽] [Finite κ] [Finite η] :
    ∃ n : ℕ, ∀ C : (Fin n → 𝔽) → κ,
      ∃ (b : Fin n → 𝔽) (L : (η → 𝔽) →ₗ[𝔽] (Fin n → 𝔽)) (c : κ),
        Function.Injective L ∧ ∀ x, C (b + L x) = c := by
  obtain ⟨n, hn⟩ :=
    Combinatorics.Subspace.exists_mono_in_high_dimension_fin 𝔽 κ η
  refine ⟨n, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hn C
  refine ⟨HalesJewett.basePoint l, HalesJewett.directionMap l, c,
    HalesJewett.directionMap_injective l, fun x => ?_⟩
  rw [← hl x]
  congr 1
  funext i
  exact (HalesJewett.apply_eq_basePoint_add_directionMap l x i).symm

/-- **Affine Ramsey theorem.**  Every finite coloring of a sufficiently large
finite-dimensional vector space over a finite field has a monochromatic
`r`-dimensional affine subspace.

The ambient bound is intentionally existential, matching the bound supplied by
Hales--Jewett.
-/
theorem affineRamsey (𝔽 κ : Type*) [Field 𝔽] [Finite 𝔽] [Finite κ] (r : ℕ) :
    ∃ n : ℕ, ∀ C : (Fin n → 𝔽) → κ,
      ∃ A : AffineSubspace 𝔽 (Fin n → 𝔽),
        Module.finrank 𝔽 A.direction = r ∧
          ∃ c : κ, ∀ y, y ∈ A → C y = c := by
  obtain ⟨n, hn⟩ :=
    exists_monochromatic_affine_embedding 𝔽 κ (Fin r)
  refine ⟨n, fun C => ?_⟩
  obtain ⟨b, L, c, hL, hC⟩ := hn C
  refine ⟨AffineSubspace.mk' b (LinearMap.range L), ?_, c, ?_⟩
  · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj hL,
      Module.finrank_pi]
    exact Fintype.card_fin r
  · intro y hy
    change y - b ∈ LinearMap.range L at hy
    obtain ⟨x, hx⟩ := hy
    have hyx : y = b + L x := by
      calc
        y = (y - b) + b := (sub_add_cancel y b).symm
        _ = L x + b := by rw [← hx]
        _ = b + L x := add_comm _ _
    rw [hyx]
    exact hC x

end GrassmannDegreeOne
