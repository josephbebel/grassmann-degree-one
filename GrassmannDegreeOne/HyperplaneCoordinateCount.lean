import GrassmannDegreeOne.GrassmannDuality
import GrassmannDegreeOne.RestrictionTables

set_option linter.style.haveILetI false

/-!
# Projective design counts for hyperplane coordinates

This module isolates the finite-projective enumeration behind the equality
of the point- and hyperplane-coordinate spans.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

noncomputable def projectivePointNumber (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, Nat.card K ^ i

noncomputable def affineFiberNumber (k : ℕ) : ℕ :=
  Nat.card K ^ (k - 1)

private theorem sum_prop_indicator_eq_card_subtype
    {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ a : A, if P a then (1 : ℝ) else 0) = Fintype.card {a // P a} := by
  classical
  norm_cast
  simp [Fintype.card_subtype]

/-- The total point-indicator sum on a `k`-space is `[k]_q`. -/
theorem sum_pointIndicator (k : ℕ) (W : Grassmannian K V k)
    [Fintype (Point K V)] :
    (∑ p : Point K V, pointIndicator K V p W) =
      projectivePointNumber K k := by
  classical
  simp only [pointIndicator]
  rw [sum_prop_indicator_eq_card_subtype]
  change (Fintype.card (Restriction.ContainedPoint W.1) : ℝ) = _
  norm_cast
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Restriction.pointEquivContained W.1).symm,
    Projectivization.card_of_finrank K W.1 W.2]
  rfl

/-- Exact remaining geometric count: a `k`-space not contained in a
hyperplane has `q^(k-1)` projective points outside it. -/
def HasOutsidePointCount (k : ℕ) : Prop :=
  ∀ (r : Covector K V) (W : Grassmannian K V k),
    ¬W.1 ≤ r.submodule.dualCoannihilator →
      Nat.card {p : Point K V //
        memSubspace K V p W.1 ∧ ¬Incident K V p r} =
        affineFiberNumber K k

noncomputable def restrictedCovector {k : ℕ}
    (W : Grassmannian K V k) (r : Covector K V) : Module.Dual K W.1 :=
  r.rep.comp W.1.subtype

omit [Finite K] in
private theorem includePoint_incident_iff_mem_restrictedKernel {k : ℕ}
    (W : Grassmannian K V k) (r : Covector K V) (p : Point K W.1) :
    Incident K V (Restriction.includePoint W.1 p) r ↔
      memSubspace K W.1 p (LinearMap.ker (restrictedCovector K V W r)) := by
  induction p using Projectivization.ind with
  | h v hv =>
      rw [Incident, Restriction.includePoint, Projectivization.map_mk]
      simp only [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      rw [Projectivization.submodule_eq r,
        RestrictionTable.mem_span_dualCoannihilator_iff, LinearMap.mem_ker]
      rfl

omit [Finite K] in
private theorem restrictedCovector_ne_zero_of_not_le {k : ℕ}
    (W : Grassmannian K V k) (r : Covector K V)
    (hWr : ¬W.1 ≤ r.submodule.dualCoannihilator) :
    restrictedCovector K V W r ≠ 0 := by
  intro hzero
  apply hWr
  intro x hx
  rw [Projectivization.submodule_eq r,
    RestrictionTable.mem_span_dualCoannihilator_iff]
  have happ := LinearMap.congr_fun hzero ⟨x, hx⟩
  simpa [restrictedCovector] using happ

noncomputable def outsidePointEquiv {k : ℕ}
    (W : Grassmannian K V k) (r : Covector K V) :
    {p : Point K V // memSubspace K V p W.1 ∧ ¬Incident K V p r} ≃
      {p : Point K W.1 //
        ¬memSubspace K W.1 p (LinearMap.ker (restrictedCovector K V W r))} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Point K V ↦ memSubspace K V p W.1)
      (fun p ↦ ¬Incident K V p r)).symm |>.trans <|
    ((Restriction.pointEquivContained W.1).symm.subtypeEquiv fun p ↦ by
      have hinc := includePoint_incident_iff_mem_restrictedKernel K V W r
        ((Restriction.pointEquivContained W.1).symm p)
      change Incident K V
          ((Restriction.pointEquivContained W.1)
            ((Restriction.pointEquivContained W.1).symm p)).1 r ↔ _ at hinc
      rw [Equiv.apply_symm_apply] at hinc
      exact not_congr hinc)

/-- The standard kernel count: a nonzero restricted functional cuts a
projective hyperplane from `W`, leaving `q^(k-1)` points. -/
theorem outsidePointCount (k : ℕ) (hk : 0 < k) :
    HasOutsidePointCount K V k := by
  classical
  intro r W hWr
  letI : FiniteDimensional K W.1 :=
    FiniteDimensional.of_finrank_pos (by rw [W.2]; exact hk)
  letI : Fintype K := Fintype.ofFinite K
  let b := Module.finBasisOfFinrankEq K W.1 W.2
  letI : Finite W.1 := Finite.of_injective (fun x ↦ b.repr x) b.repr.injective
  letI : Fintype W.1 := Fintype.ofFinite W.1
  let f := restrictedCovector K V W r
  have hf : f ≠ 0 := restrictedCovector_ne_zero_of_not_le K V W r hWr
  have hker : Module.finrank K (LinearMap.ker f) = k - 1 := by
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [W.2] at hdim
    omega
  letI : Fintype (Point K W.1) := Fintype.ofFinite (Point K W.1)
  letI : Fintype (Point K (LinearMap.ker f)) :=
    Fintype.ofFinite (Point K (LinearMap.ker f))
  rw [Nat.card_congr (outsidePointEquiv K V W r)]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl
    (fun p : Point K W.1 ↦ memSubspace K W.1 p (LinearMap.ker f))]
  rw [Fintype.card_congr (Restriction.pointEquivContained (LinearMap.ker f)).symm]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Projectivization.card_of_finrank K W.1 W.2,
    Projectivization.card_of_finrank K (LinearMap.ker f) hker]
  unfold affineFiberNumber
  have hsum :
      (∑ i ∈ Finset.range k, Nat.card K ^ i) =
        (∑ i ∈ Finset.range (k - 1), Nat.card K ^ i) +
          Nat.card K ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    calc
      _ = ∑ i ∈ Finset.range ((k - 1) + 1), Nat.card K ^ i :=
        congrArg (fun n ↦ ∑ i ∈ Finset.range n, Nat.card K ^ i) hk'
      _ = _ := by rw [Finset.sum_range_succ]
  rw [hsum]
  omega

noncomputable def hyperplaneDesignCountLaw_of_outsidePointCount
    [Fintype (Point K V)] (k : ℕ) (hk : 0 < k)
    (houtside : HasOutsidePointCount K V k) :
    HyperplaneDesignCountLaw K V k where
  pointCount := projectivePointNumber K k
  outsideCount := affineFiberNumber K k
  pointCount_ne_zero := by
    norm_cast
    unfold projectivePointNumber
    have hzero : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
    have hone : 1 ≤ ∑ i ∈ Finset.range k, Nat.card K ^ i := by
      simpa using (Finset.single_le_sum
        (s := Finset.range k) (f := fun i ↦ Nat.card K ^ i)
        (fun i _ ↦ Nat.zero_le _) hzero)
    omega
  outsideCount_ne_zero := by
    norm_cast
    exact pow_ne_zero _
      (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  total_points := fun W ↦ sum_pointIndicator K V k W
  points_outside_hyperplane r W := by
    classical
    by_cases hWr : W.1 ≤ r.submodule.dualCoannihilator
    · have hnone : ∀ p, memSubspace K V p W.1 → Incident K V p r :=
        fun p hp ↦ hp.trans hWr
      rw [show hyperplaneIndicator K V r W = 1 by
        simp [hyperplaneIndicator, hWr]]
      simp only [sub_self, mul_zero]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hpW : memSubspace K V p W.1
      · simp [pointOutsideHyperplaneTerm, hnone p hpW]
      · simp [pointOutsideHyperplaneTerm, pointIndicator, hpW]
    · rw [show hyperplaneIndicator K V r W = 0 by
          simp [hyperplaneIndicator, hWr]]
      simp only [sub_zero, mul_one]
      calc
        (∑ p : Point K V,
            if ¬Incident K V p r then pointIndicator K V p W else 0) =
            ∑ p : Point K V,
              if memSubspace K V p W.1 ∧ ¬Incident K V p r
              then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hpW : memSubspace K V p W.1 <;>
            by_cases hpr : Incident K V p r <;>
            simp [pointIndicator, hpW, hpr]
        _ = Nat.card {p : Point K V //
              memSubspace K V p W.1 ∧ ¬Incident K V p r} :=
          (by simpa only [Nat.card_eq_fintype_card] using
            (sum_prop_indicator_eq_card_subtype
              (fun p : Point K V ↦
                memSubspace K V p W.1 ∧ ¬Incident K V p r)))
        _ = affineFiberNumber K k := by
          norm_cast
          exact houtside r W hWr

noncomputable def dualityTransportLaws_of_outsidePointCounts
    [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n)
    (hprimal : HasOutsidePointCount K V k)
    (hdual : HasOutsidePointCount K (Module.Dual K V) (n - k)) :
    DualityTransportLaws K V n k hn hkpos hklt where
  primalDesignCounts :=
    hyperplaneDesignCountLaw_of_outsidePointCount K V k hkpos hprimal
  dualDesignCounts :=
    hyperplaneDesignCountLaw_of_outsidePointCount K (Module.Dual K V)
      (n - k) (Nat.sub_pos_of_lt hklt) hdual

theorem isDOT_iff_of_outsidePointCounts
    [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n)
    (hprimal : HasOutsidePointCount K V k)
    (hdual : HasOutsidePointCount K (Module.Dual K V) (n - k)) :
    IsDOT K V k ↔ IsDOT K (Module.Dual K V) (n - k) :=
  isDOT_iff_of_dualityTransportLaws K V n k hn hkpos hklt
    (dualityTransportLaws_of_outsidePointCounts K V n k hn hkpos hklt
      hprimal hdual)

noncomputable def hyperplaneDesignCountLaw
    [Fintype (Point K V)] (k : ℕ) (hk : 0 < k) :
    HyperplaneDesignCountLaw K V k :=
  hyperplaneDesignCountLaw_of_outsidePointCount K V k hk
    (outsidePointCount K V k hk)

noncomputable def dualityTransportLaws
    [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n) :
    DualityTransportLaws K V n k hn hkpos hklt where
  primalDesignCounts := hyperplaneDesignCountLaw K V k hkpos
  dualDesignCounts := hyperplaneDesignCountLaw K (Module.Dual K V)
    (n - k) (Nat.sub_pos_of_lt hklt)

/-- Unconditional DOT duality over a finite field, in positive dimension and
positive codimension. -/
theorem isDOT_duality
    [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n) :
    IsDOT K V k ↔ IsDOT K (Module.Dual K V) (n - k) :=
  isDOT_iff_of_dualityTransportLaws K V n k hn hkpos hklt
    (dualityTransportLaws K V n k hn hkpos hklt)

end GrassmannDegreeOne
