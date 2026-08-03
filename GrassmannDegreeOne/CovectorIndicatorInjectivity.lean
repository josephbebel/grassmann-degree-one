import GrassmannDegreeOne.TrivialFormUniqueness

/-!
# Injectivity of projective hyperplane indicators

Equality of hyperplane-indicator functions determines the projective
covector.  This is the covector-recovery step needed after the point terms of
two mixed forms have been identified.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]

theorem covector_eq_of_hyperplaneIndicator_eq
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r s : Covector K M) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : ∀ W : Grassmannian K M k,
      hyperplaneIndicator K M r W = hyperplaneIndicator K M s W) :
    r = s := by
  have kernel_le (a b : Covector K M)
      (hab : ∀ W : Grassmannian K M k,
        hyperplaneIndicator K M a W = hyperplaneIndicator K M b W) :
      a.submodule.dualCoannihilator ≤
        b.submodule.dualCoannihilator := by
    intro x hxr
    by_cases hx0 : x = 0
    · subst x
      exact Submodule.zero_mem _
    · let p : Point K M := Projectivization.mk K x hx0
      have hpa : Incident K M p a := by
        unfold Incident
        change Submodule.span K {x} ≤ a.submodule.dualCoannihilator
        rw [Submodule.span_singleton_le_iff_mem]
        exact hxr
      obtain ⟨W, hpW, hWa⟩ :=
        TrivialForm.exists_grassmannian_point_mem_le_covectorKernel
          K M p a hpa h1k hkM
      have hWb : W.1 ≤ b.submodule.dualCoannihilator := by
        apply (TrivialForm.hyperplaneIndicator_eq_one_iff K M b W).1
        rw [← hab W]
        exact (TrivialForm.hyperplaneIndicator_eq_one_iff K M a W).2 hWa
      apply hWb
      apply hpW
      change x ∈ Submodule.span K {x}
      exact Submodule.mem_span_singleton_self x
  have hle := kernel_le r s heval
  have hge := kernel_le s r (fun W => (heval W).symm)
  have hkernels : r.submodule.dualCoannihilator =
      s.submodule.dualCoannihilator := le_antisymm hle hge
  apply Projectivization.submodule_injective
  calc
    r.submodule = r.submodule.dualCoannihilator.dualAnnihilator :=
      (Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := r.submodule)).symm
    _ = s.submodule.dualCoannihilator.dualAnnihilator :=
      congrArg (fun W : Subspace K M => W.dualAnnihilator) hkernels
    _ = s.submodule :=
      Subspace.dualCoannihilator_dualAnnihilator_eq (W := s.submodule)

end GrassmannDegreeOne
