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

theorem pointIndicator_transport (e : M ≃ₗ[K] N) {k : ℕ}
    (p : Point K M) (Y : Grassmannian K N k) :
    pointIndicator K M p ((grassmannianEquiv K e k).symm Y) =
      pointIndicator K N (projectivizationLinearEquiv K e p) Y := by
  let X := (grassmannianEquiv K e k).symm Y
  have hpull : RestrictionTable.pullPoint e
      (projectivizationLinearEquiv K e p) = p := by
    change (projectivizationLinearEquiv K e).symm
      (projectivizationLinearEquiv K e p) = p
    exact (projectivizationLinearEquiv K e).symm_apply_apply p
  have hmap : RestrictionTable.linearEquivGrassmannian e X = Y := by
    exact (grassmannianEquiv K e k).apply_symm_apply Y
  simpa [X, hpull, hmap] using
    (RestrictionTable.pointIndicator_pullPoint e
      (projectivizationLinearEquiv K e p) X)

/-- Degree-one expansions transport by reindexing projective points. -/
theorem transportFunction_hasDegreeOne
    [Fintype (Point K M)] [Fintype (Point K N)]
    (e : M ≃ₗ[K] N) {k : ℕ}
    (f : Grassmannian K M k → ℝ)
    (hf : HasDegreeOne K M f) :
    HasDegreeOne K N (transportFunction K e f) := by
  classical
  obtain ⟨c, hc⟩ := hf
  let pE := projectivizationLinearEquiv K e
  refine ⟨fun q ↦ c (pE.symm q), fun Y ↦ ?_⟩
  let X := (grassmannianEquiv K e k).symm Y
  calc
    transportFunction K e f Y = f X := rfl
    _ = ∑ p : Point K M, c p * pointIndicator K M p X := hc X
    _ = ∑ p : Point K M,
        c p * pointIndicator K N (pE p) Y := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← pointIndicator_transport K e p Y]
    _ = ∑ q : Point K N,
        c (pE.symm q) * pointIndicator K N q Y := by
      simpa [pE] using (pE.sum_comp (fun q ↦
        c (pE.symm q) * pointIndicator K N q Y))

theorem transportFunction_hasDegreeOne_iff
    [Fintype (Point K M)] [Fintype (Point K N)]
    (e : M ≃ₗ[K] N) {k : ℕ}
    (f : Grassmannian K M k → ℝ) :
    HasDegreeOne K N (transportFunction K e f) ↔
      HasDegreeOne K M f := by
  constructor
  · intro h
    have hback := transportFunction_hasDegreeOne K e.symm
      (transportFunction K e f) h
    have hround : transportFunction K e.symm
        (transportFunction K e f) = f := by
      exact transportGrassmannFunction_roundtrip K
        (grassmannianEquiv K e k) f
    simpa [hround] using hback
  · exact transportFunction_hasDegreeOne K e f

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
    change TrivialForm.eval (𝔽 := K) (V := M) t
        (RestrictionTable.linearEquivGrassmannian e.symm Y) =
      TrivialForm.eval (𝔽 := K) (V := N)
        (RestrictionTable.pullTrivialForm e.symm t) Y
    exact (RestrictionTable.eval_pullTrivialForm e.symm t Y).symm

/-- DOT is invariant under a linear equivalence of ambient spaces. -/
theorem isDOT_iff [Fintype (Point K M)] [Fintype (Point K N)]
    (e : M ≃ₗ[K] N) (k : ℕ) :
    IsDOT K M k ↔ IsDOT K N k := by
  constructor
  · intro hM g hgbool hgdegree
    let f := transportFunction K e.symm g
    have hfbool : IsBoolean K M f :=
      (transportFunction_isBoolean_iff K e.symm g).2 hgbool
    have hfdegree : HasDegreeOne K M f :=
      (transportFunction_hasDegreeOne_iff K e.symm g).2 hgdegree
    have hftrivial := hM f hfbool hfdegree
    have ht := (transportFunction_isTrivial_iff K e f).2 hftrivial
    have hround : transportFunction K e f = g := by
      exact transportGrassmannFunction_roundtrip K
        (grassmannianEquiv K e.symm k) g
    simpa [hround] using ht
  · intro hN f hfbool hfdegree
    let g := transportFunction K e f
    have hgbool : IsBoolean K N g :=
      (transportFunction_isBoolean_iff K e f).2 hfbool
    have hgdegree : HasDegreeOne K N g :=
      (transportFunction_hasDegreeOne_iff K e f).2 hfdegree
    have hgtrivial := hN g hgbool hgdegree
    exact (transportFunction_isTrivial_iff K e f).1 hgtrivial

end LinearEquivTransport
end GrassmannDegreeOne
