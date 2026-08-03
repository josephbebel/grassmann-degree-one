import GrassmannDegreeOne.AffineRamsey
import GrassmannDegreeOne.GrassmannConnectivity

/-!
# Transporting affine Ramsey into an arbitrary reference space

`exists_monochromatic_affine_embedding` is stated for a coordinate space of
one particular dimension.  The coefficient-isolation argument instead has a
large homogeneous reference subspace `U` and needs to apply affine Ramsey
inside `U`.  This file supplies that presentation-independent interface.

The proof selects a coordinate-sized subspace of `U`, transports its coloring
across a linear equivalence, applies the existing coordinate theorem, and
then includes the resulting affine embedding back into `U`.
-/

namespace GrassmannDegreeOne

open Function

variable (K : Type*) [Field K] [Finite K]

/-- Affine Ramsey, transported into every sufficiently large
finite-dimensional `K`-vector space.

The conclusion retains the injective affine parametrization needed by the
iterated coefficient-coloring argument. -/
theorem exists_monochromatic_affine_embedding_in_finiteDimensional
    (κ η : Type*) [Finite κ] [Finite η] :
    ∃ n : ℕ,
      ∀ (U : Type*) [AddCommGroup U] [Module K U] [FiniteDimensional K U],
        n ≤ Module.finrank K U →
        ∀ color : U → κ,
          ∃ (b : U) (L : (η → K) →ₗ[K] U) (monochromaticColor : κ),
            Function.Injective L ∧
              ∀ x, color (b + L x) = monochromaticColor := by
  obtain ⟨n, hn⟩ := exists_monochromatic_affine_embedding K κ η
  refine ⟨n, ?_⟩
  intro U _ _ _ hnU color
  obtain ⟨S, hS⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K U n hnU
  let e : (Fin n → K) ≃ₗ[K] S :=
    LinearEquiv.ofFinrankEq (Fin n → K) S (by
      rw [Module.finrank_fin_fun, hS])
  let transportedColor : (Fin n → K) → κ := fun x => color (S.subtype (e x))
  obtain ⟨b, L, c, hL, hmono⟩ := hn transportedColor
  let includedBase : U := S.subtype (e b)
  let includedDirection : (η → K) →ₗ[K] U :=
    S.subtype.comp (e.toLinearMap.comp L)
  have hIncludedDirection : Function.Injective includedDirection :=
    S.injective_subtype.comp (e.injective.comp hL)
  refine ⟨includedBase, includedDirection, c, hIncludedDirection, ?_⟩
  intro x
  simpa [transportedColor, includedBase, includedDirection] using hmono x

/-- Dimension-indexed version of transported affine Ramsey.  Every large
finite-dimensional reference space contains a monochromatic affine subspace
of the requested direction dimension. -/
theorem affineRamsey_in_finiteDimensional
    (κ : Type*) [Finite κ] (r : ℕ) :
    ∃ n : ℕ,
      ∀ (U : Type*) [AddCommGroup U] [Module K U] [FiniteDimensional K U],
        n ≤ Module.finrank K U →
        ∀ color : U → κ,
          ∃ A : AffineSubspace K U,
            Module.finrank K A.direction = r ∧
              ∃ monochromaticColor : κ,
                ∀ y, y ∈ A → color y = monochromaticColor := by
  obtain ⟨n, hn⟩ :=
    exists_monochromatic_affine_embedding_in_finiteDimensional K κ (Fin r)
  refine ⟨n, ?_⟩
  intro U _ _ _ hnU color
  obtain ⟨b, L, c, hL, hmono⟩ := hn U hnU color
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
    exact hmono x

end GrassmannDegreeOne
