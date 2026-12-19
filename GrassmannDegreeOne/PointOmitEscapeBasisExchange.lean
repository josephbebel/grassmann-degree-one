import GrassmannDegreeOne.PointIndicatorInjectivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The point/omission/escape basis exchange

This is the three-incidence realization needed in the remaining
cross-incident mixed-marker case.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]

theorem exists_grassmannian_point_mem_point_not_mem_not_le_kernel
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r : Covector K M)
    (hpq : p ≠ q) (_hpr : Incident K M p r)
    (hqr : ¬Incident K M q r)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M) :
    ∃ W : Grassmannian K M k,
      memSubspace K M p W.1 ∧
        ¬memSubspace K M q W.1 ∧
        ¬W.1 ≤ r.submodule.dualCoannihilator := by
  let H := r.submodule.dualCoannihilator
  obtain ⟨W₀, hpW₀, hqW₀⟩ :=
    exists_grassmannian_containing_point_omitting_point
      K p q hpq (by omega) hkM
  by_cases hW₀H : W₀.1 ≤ H
  · let P : Submodule K W₀.1 := p.submodule.comap W₀.1.subtype
    have hPdim : Module.finrank K P = 1 :=
      (Submodule.comapSubtypeEquivOfLe hpW₀).finrank_eq.trans
        p.finrank_submodule
    have hPlt : Module.finrank K P < Module.finrank K W₀.1 := by
      rw [hPdim, W₀.2]
      omega
    obtain ⟨h, hh⟩ := P.exists_of_finrank_lt hPlt
    have hhP : h ∉ P := by simpa using hh 1 one_ne_zero
    have hh0 : h ≠ 0 := fun hhzero => hhP (by simp [hhzero])
    have hPspan : Disjoint P (K ∙ h) :=
      P.disjoint_span_singleton_of_notMem hhP
    obtain ⟨C, hC⟩ := ((K ∙ h) ⊔ P).exists_isCompl
    let D : Submodule K W₀.1 := P ⊔ C
    have hspanD : IsCompl (K ∙ h) D := by
      exact hPspan.symm.isCompl_sup_right_of_isCompl_sup_left hC
    have hDdim : Module.finrank K D = k - 1 := by
      have hdim := Submodule.finrank_add_eq_of_isCompl hspanD
      rw [finrank_span_singleton hh0, W₀.2] at hdim
      omega
    let Dₐ : Submodule K M := D.map W₀.1.subtype
    have hDₐdim : Module.finrank K Dₐ = k - 1 :=
      (Submodule.finrank_map_subtype_eq W₀.1 D).trans hDdim
    have hDₐW₀ : Dₐ ≤ W₀.1 := by
      rintro _ ⟨d, _, rfl⟩
      exact d.2
    have hDₐH : Dₐ ≤ H := hDₐW₀.trans hW₀H
    have hpDₐ : p.submodule ≤ Dₐ := by
      intro y hy
      let y₀ : W₀.1 := ⟨y, hpW₀ hy⟩
      have hyP : y₀ ∈ P := by
        change y ∈ p.submodule
        exact hy
      exact ⟨y₀, (show P ≤ D from le_sup_left) hyP, rfl⟩
    have hhDₐ : (h : M) ∉ Dₐ := by
      intro hhmem
      rcases hhmem with ⟨d, hdD, hdh⟩
      have hdh' : d = h := Subtype.ext hdh
      subst d
      have hhbot := hspanD.disjoint.le_bot
        ⟨Submodule.mem_span_singleton_self h, hdD⟩
      exact hh0 (by simpa using hhbot)
    have hqrepH : q.rep ∉ H := by
      intro hqH
      apply hqr
      rw [Incident, Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem]
      exact hqH
    have hhH : (h : M) ∈ H := hW₀H h.2
    let x : M := q.rep + (h : M)
    have hxH : x ∉ H := by
      intro hxmem
      apply hqrepH
      have := H.sub_mem hxmem hhH
      simpa [x] using this
    have hx0 : x ≠ 0 := fun hxzero => hxH (by simp [hxzero])
    have hxDₐ : x ∉ Dₐ := fun hxmem => hxH (hDₐH hxmem)
    let W : Submodule K M := Dₐ ⊔ (K ∙ x)
    have hdisj : Disjoint Dₐ (K ∙ x) :=
      Dₐ.disjoint_span_singleton_of_notMem hxDₐ
    have hWdim : Module.finrank K W = k := by
      dsimp only [W]
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq Dₐ (K ∙ x)
      rw [hdisj.eq_bot, finrank_bot, add_zero, hDₐdim,
        finrank_span_singleton hx0] at hdim
      omega
    have hpW : p.submodule ≤ W := hpDₐ.trans le_sup_left
    have hWH : ¬W ≤ H := by
      intro hle
      apply hxH
      apply hle
      change x ∈ Dₐ ⊔ (K ∙ x)
      exact (le_sup_right : K ∙ x ≤ Dₐ ⊔ (K ∙ x))
        (Submodule.mem_span_singleton_self x)
    refine ⟨⟨W, hWdim⟩, hpW, ?_, hWH⟩
    intro hqW
    have hqrepSub : q.rep ∈ q.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self q.rep
    have hqrepW : q.rep ∈ W := hqW hqrepSub
    rcases Submodule.mem_sup.1 hqrepW with ⟨d, hdD, z, hz, hsum⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hdH : d ∈ H := hDₐH hdD
    have hscalar : (1 - a) • q.rep ∈ H := by
      have heq : (1 - a) • q.rep = d + a • (h : M) := by
        dsimp [x] at hsum ⊢
        calc
          (1 - a) • q.rep = q.rep - a • q.rep := by module
          _ = (d + a • (q.rep + (h : M))) - a • q.rep := by rw [hsum]
          _ = d + a • (h : M) := by module
      rw [heq]
      exact H.add_mem hdH (H.smul_mem a hhH)
    have ha : a = 1 := by
      by_cases ha0 : 1 - a = 0
      · exact (sub_eq_zero.mp ha0).symm
      · exfalso
        apply hqrepH
        have hinv := H.smul_mem (1 - a)⁻¹ hscalar
        simpa [smul_smul, ha0] using hinv
    apply hhDₐ
    have hhEq : (h : M) = -d := by
      dsimp [x] at hsum
      rw [ha, one_smul] at hsum
      apply eq_neg_of_add_eq_zero_left
      calc
        (h : M) + d = (d + (q.rep + (h : M))) - q.rep := by module
        _ = q.rep - q.rep := by rw [hsum]
        _ = 0 := sub_self q.rep
    rw [hhEq]
    exact Dₐ.neg_mem hdD
  · exact ⟨W₀, hpW₀, hqW₀, hW₀H⟩

end GrassmannDegreeOne
