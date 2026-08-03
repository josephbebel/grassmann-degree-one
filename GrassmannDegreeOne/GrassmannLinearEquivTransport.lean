import GrassmannDegreeOne.RestrictionCommonIntersection

/-!
# Transport along an ambient linear equivalence

This file packages the routine invariance statements needed to move DOT
between an abstract finite-dimensional space and a coordinate model.
-/

namespace GrassmannDegreeOne
namespace LinearEquivTransport

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]
variable {M N : Type*}
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- A linear equivalence induces an equivalence of Grassmannians of a fixed
dimension. -/
noncomputable def grassmannianEquiv (e : M ≃ₗ[K] N) (k : ℕ) :
    Grassmannian K M k ≃ Grassmannian K N k where
  toFun := RestrictionTable.linearEquivGrassmannian e
  invFun := RestrictionTable.linearEquivGrassmannian e.symm
  left_inv X := by
    apply Subtype.ext
    ext x
    simp [RestrictionTable.linearEquivGrassmannian,
      Submodule.mem_map_equiv]
  right_inv X := by
    apply Subtype.ext
    ext x
    simp [RestrictionTable.linearEquivGrassmannian,
      Submodule.mem_map_equiv]

/-- Transport a Grassmannian function through an ambient linear
equivalence. -/
noncomputable def transportFunction (e : M ≃ₗ[K] N) {k : ℕ}
    (f : Grassmannian K M k → ℝ) : Grassmannian K N k → ℝ :=
  transportGrassmannFunction K (grassmannianEquiv K e k) f

theorem transportFunction_isBoolean_iff (e : M ≃ₗ[K] N) {k : ℕ}
    (f : Grassmannian K M k → ℝ) :
    IsBoolean K N (transportFunction K e f) ↔ IsBoolean K M f :=
  transportGrassmannFunction_isBoolean_iff K (grassmannianEquiv K e k) f

/-- Pulling all eight trivial constructors through the inverse linear
equivalence transports triviality. -/
theorem transportFunction_isTrivial_iff (e : M ≃ₗ[K] N) {k : ℕ}
    (f : Grassmannian K M k → ℝ) :
    IsTrivial K N (transportFunction K e f) ↔ IsTrivial K M f := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨RestrictionTable.pullTrivialForm e s, ?_⟩
    funext X
    have h := congrFun hs
      (RestrictionTable.linearEquivGrassmannian e X)
    have hround := (grassmannianEquiv K e k).left_inv X
    change (grassmannianEquiv K e k).symm
      (RestrictionTable.linearEquivGrassmannian e X) = X at hround
    change f ((grassmannianEquiv K e k).symm
        (RestrictionTable.linearEquivGrassmannian e X)) =
      TrivialForm.eval (𝔽 := K) (V := N) s
        (RestrictionTable.linearEquivGrassmannian e X) at h
    rw [hround] at h
    have h' : f X = TrivialForm.eval (𝔽 := K) (V := N) s
        (RestrictionTable.linearEquivGrassmannian e X) := by
      simpa [transportFunction] using h
    exact h'.trans (RestrictionTable.eval_pullTrivialForm e s X).symm
  · rintro ⟨t, rfl⟩
    refine ⟨RestrictionTable.pullTrivialForm e.symm t, ?_⟩
    funext Y
    simpa [transportFunction, grassmannianEquiv] using
      (RestrictionTable.eval_pullTrivialForm e.symm t Y).symm

end LinearEquivTransport
end GrassmannDegreeOne
