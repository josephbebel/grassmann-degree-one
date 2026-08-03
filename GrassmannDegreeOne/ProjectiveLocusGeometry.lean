import GrassmannDegreeOne.CPlusZeroOneLocus
import GrassmannDegreeOne.ProjectivePlaneDesign
import Mathlib.LinearAlgebra.Projectivization.Subspace

/-!
# Projective-locus geometry for Step 2

This file discharges the two geometric principles isolated in
`CPlusZeroOneLocus`.  A line-closed set of projective points is made directly
into a `Projectivization.Subspace`; Mathlib's order equivalence turns it into
a linear submodule.  For the codimension statement, a complement of a
hypothetical codimension-at-least-two submodule contains a projective line
disjoint from it.
-/

namespace GrassmannDegreeOne.GeneralQ.CPlusZeroOneLocus

open scoped LinearAlgebra.Projectivization
open ProjectivePlaneGeometry

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- A line-closed zero-one locus is the projectivization of a linear
submodule. -/
theorem lineClosedRealizationPrinciple :
    LineClosedRealizationPrinciple K V := by
  intro c hclosed
  let P : Projectivization.Subspace K V :=
    { carrier := {p | InZeroOne (c p)}
      mem_add' := by
        intro v w hv hw hvw hvP hwP
        let p : Point K V := Projectivization.mk K v hv
        let q : Point K V := Projectivization.mk K w hw
        by_cases hpq : p = q
        · rcases (Projectivization.mk_eq_mk_iff' K v w hv hw).mp hpq with
            ⟨a, ha⟩
          have hsum : Projectivization.mk K (v + w) hvw = q := by
            apply (Projectivization.mk_eq_mk_iff' K (v + w) w hvw hw).mpr
            refine ⟨a + 1, ?_⟩
            rw [add_smul, one_smul, ha]
          change InZeroOne (c (Projectivization.mk K (v + w) hvw))
          rw [hsum]
          exact hwP
        · let L : Grassmannian K V 2 := pairLine K V p q hpq
          apply hclosed L p q
            (left_mem_pairLine K V p q hpq)
            (right_mem_pairLine K V p q hpq) hpq hvP hwP
              (Projectivization.mk K (v + w) hvw)
          change K ∙ (v + w) ≤ p.submodule ⊔ q.submodule
          rw [Submodule.span_singleton_le_iff_mem]
          change v + w ∈ p.submodule ⊔ q.submodule
          apply (p.submodule ⊔ q.submodule).add_mem
          · have hvp : v ∈ p.submodule := by
              simpa [p, Projectivization.submodule_mk] using
                Submodule.mem_span_singleton_self v
            exact (le_sup_left : p.submodule ≤ p.submodule ⊔ q.submodule) hvp
          · have hwq : w ∈ q.submodule := by
              simpa [q, Projectivization.submodule_mk] using
                Submodule.mem_span_singleton_self w
            exact (le_sup_right : q.submodule ≤ p.submodule ⊔ q.submodule) hwq }
  refine ⟨Projectivization.Subspace.submodule P, ?_⟩
  intro p
  change InZeroOne (c p) ↔
    p.submodule ≤ Projectivization.Subspace.submodule P
  rw [← Submodule.mem_projectivization_iff_submodule_le]
  change InZeroOne (c p) ↔ p ∈
    (Projectivization.Subspace.submodule P).projectivization
  rw [Projectivization.Subspace.submodule.symm_apply_apply]
  rfl

/-- A submodule meeting every projective line has codimension at most one. -/
theorem lineMeetingCodimensionPrinciple [FiniteDimensional K V] :
    LineMeetingCodimensionPrinciple K V := by
  intro S hmeet
  by_contra hcodim
  have hgap : Module.finrank K S + 2 ≤ Module.finrank K V := by omega
  obtain ⟨T, hST⟩ := S.exists_isCompl
  have hdimST : Module.finrank K S + Module.finrank K T =
      Module.finrank K V := Submodule.finrank_add_eq_of_isCompl hST
  have hTdim : 2 ≤ Module.finrank K T := by omega
  obtain ⟨W, hWdim⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K T 2 hTdim
  let D : Submodule K V := W.map T.subtype
  have hDdim : Module.finrank K D = 2 := by
    exact (Submodule.finrank_map_subtype_eq T W).trans hWdim
  have hDleT : D ≤ T := by
    exact T.map_subtype_le W
  let L : Grassmannian K V 2 := ⟨D, hDdim⟩
  obtain ⟨p, hpL, hpS⟩ := hmeet L
  have hpT : p.submodule ≤ T := hpL.trans hDleT
  have hpbot : p.submodule ≤ ⊥ := by
    rw [← hST.disjoint.eq_bot]
    exact le_inf hpS hpT
  have hpointZero : Module.finrank K p.submodule = 0 := by
    rw [show p.submodule = ⊥ from bot_unique hpbot, finrank_bot]
  rw [p.finrank_submodule] at hpointZero
  omega

/-- The six-pattern Step 2 reduction with no residual geometric
hypotheses. -/
theorem exists_zeroOne_subspace_codim_le_one_unconditional
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (D : LineCertificateFamily K V c) :
    ∃ S : Submodule K V,
      (∀ p : Point K V, InZeroOne (c p) ↔ memSubspace K V p S) ∧
      Module.finrank K V ≤ Module.finrank K S + 1 :=
  exists_zeroOne_subspace_codim_le_one K V hK c D
    (lineClosedRealizationPrinciple K V)
    (lineMeetingCodimensionPrinciple K V)

end GrassmannDegreeOne.GeneralQ.CPlusZeroOneLocus
