import GrassmannDegreeOne.TrivialFormUniqueness

/-!
# Injectivity of projective point indicators

Distinct projective points can be separated by a `k`-subspace as soon as
`k` is positive and the ambient space has one spare dimension.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]

private theorem pointSubmodules_disjoint
    {M : Type*} [AddCommGroup M] [Module K M]
    (p q : Point K M) (hpq : p ≠ q) :
    Disjoint p.submodule q.submodule := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  let r : Point K M := Projectivization.mk K x hx0
  have hrp : r.submodule ≤ p.submodule := by
    rw [Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact hx.1
  have hrq : r.submodule ≤ q.submodule := by
    rw [Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact hx.2
  have hrpEq : r.submodule = p.submodule :=
    Submodule.eq_of_le_of_finrank_eq hrp
      (r.finrank_submodule.trans p.finrank_submodule.symm)
  have hrqEq : r.submodule = q.submodule :=
    Submodule.eq_of_le_of_finrank_eq hrq
      (r.finrank_submodule.trans q.finrank_submodule.symm)
  exact hpq (Projectivization.submodule_injective
    (hrpEq.symm.trans hrqEq))

theorem exists_grassmannian_containing_point_omitting_point
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (hpq : p ≠ q)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M) :
    ∃ W : Grassmannian K M k,
      memSubspace K M p W.1 ∧ ¬memSubspace K M q W.1 := by
  have hqp : Disjoint q.submodule p.submodule :=
    (pointSubmodules_disjoint K p q hpq).symm
  obtain ⟨C, hC⟩ := (q.submodule ⊔ p.submodule).exists_isCompl
  let Q : Submodule K M := p.submodule ⊔ C
  have hqQ : IsCompl q.submodule Q := by
    exact hqp.isCompl_sup_right_of_isCompl_sup_left hC
  have hpQ : p.submodule ≤ Q := le_sup_left
  have hkQ : k ≤ Module.finrank K Q := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hqQ
    rw [q.finrank_submodule] at hdim
    omega
  let P : Submodule K Q := p.submodule.comap Q.subtype
  have hPdim : Module.finrank K P = 1 :=
    (Submodule.comapSubtypeEquivOfLe hpQ).finrank_eq.trans
      p.finrank_submodule
  obtain ⟨D, hPD, hDdim⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional K Q
      P k (by omega) hkQ
  let W : Submodule K M := D.map Q.subtype
  have hWdim : Module.finrank K W = k :=
    (Submodule.finrank_map_subtype_eq Q D).trans hDdim
  have hWQ : W ≤ Q := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hpW : p.submodule ≤ W := by
    intro x hx
    let xQ : Q := ⟨x, hpQ hx⟩
    have hxP : xQ ∈ P := by
      change x ∈ p.submodule
      exact hx
    exact ⟨xQ, hPD hxP, rfl⟩
  refine ⟨⟨W, hWdim⟩, hpW, ?_⟩
  intro hqW
  have hqbot : q.submodule ≤ ⊥ := fun x hx =>
    hqQ.disjoint.le_bot ⟨hx, hWQ (hqW hx)⟩
  have hdimle := Submodule.finrank_mono hqbot
  rw [q.finrank_submodule, finrank_bot] at hdimle
  omega

theorem point_eq_of_pointIndicator_eq
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : ∀ W : Grassmannian K M k,
      pointIndicator K M p W = pointIndicator K M q W) :
    p = q := by
  by_contra hpq
  obtain ⟨W, hpW, hqW⟩ :=
    exists_grassmannian_containing_point_omitting_point K p q hpq h1k hkM
  have h := heval W
  simp [pointIndicator, hpW, hqW] at h

end GrassmannDegreeOne
