import GrassmannDegreeOne.AffineChartIsolationComposition

/-!
# The prescribed-target affine-Ramsey handoff

The existing complete chart chooses `u₀` after the affine basepoint `p` and
therefore isolates `[u₀+p]`.  To isolate the prescribed point `[p]`, one
additional conclusion is needed: the coefficients at `[alpha*u₀+p]` must
be independent of the nonzero scalar `alpha`.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization OnePoint

variable (K : Type*) [Field K] [Finite K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A Boolean sum of `q` values from `{0,1/q}` is uniform. -/
theorem zero_or_invCard_family_uniform
    (d : K → ℝ)
    (hvalues : ∀ a, d a = 0 ∨ d a = 1 / (Nat.card K : ℝ))
    (hsum : (∑ a, d a) = 0 ∨ (∑ a, d a) = 1) :
    (∀ a, d a = 0) ∨ ∀ a, d a = 1 / (Nat.card K : ℝ) := by
  have hqpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  rcases hsum with hzero | hone
  · left
    have hnonneg : ∀ a, 0 ≤ d a := by
      intro a
      rcases hvalues a with ha | ha
      · simp [ha]
      · rw [ha]
        exact (one_div_pos.mpr hqpos).le
    have hall : d = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    exact fun a ↦ congrFun hall a
  · right
    have hcompNonneg : ∀ a, 0 ≤ 1 / (Nat.card K : ℝ) - d a := by
      intro a
      rcases hvalues a with ha | ha
      · rw [ha, sub_zero]
        exact (one_div_pos.mpr hqpos).le
      · simp [ha]
    have hcompSum : (∑ a : K, (1 / (Nat.card K : ℝ) - d a)) = 0 := by
      rw [Finset.sum_sub_distrib, hone]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have hcard : Fintype.card K = Nat.card K := Fintype.card_eq_nat_card
      rw [hcard]
      field_simp
      ring
    have hall : (fun a : K ↦ 1 / (Nat.card K : ℝ) - d a) = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg hcompNonneg).mp hcompSum
    intro a
    simpa using (sub_eq_zero.mp (congrFun hall a)).symm

/-- Minimal strengthening of the complete `r=1` chart that suffices to
isolate its prescribed affine basepoint. -/
structure PrescribedTargetCoefficientAffineChartOneData
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (c : Point K V → ℝ)
    extends CompleteCoefficientAffineChartOneData K S p hp c where
  crossNonzeroLayers : ∀ α : K, α ≠ 0 →
    c (coefficientChartPoint K S p hp (α • u₀)) =
      c (coefficientChartPoint K S p hp u₀)

/-- The strengthened chart isolates the prescribed point `[p]`, not merely
the emergent point `[u₀+p]`. -/
noncomputable def
    PrescribedTargetCoefficientAffineChartOneData.isolationWitness
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (D : PrescribedTargetCoefficientAffineChartOneData K S p hp c)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0) :
    AffineFlatIsolationWitness K V c
      (Projectivization.mk K p (fun h ↦ hp (h.symm ▸ S.zero_mem))) := by
  let e : Fin 1 → K := fun _ ↦ 1
  have he : e ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hEe : D.E₀ e ≠ 0 := fun h ↦
    he (D.injective (h.trans (map_zero D.E₀).symm))
  have hu₀ : D.u₀ ≠ 0 := by
    intro hu
    apply D.transverse
    refine ⟨0, ?_⟩
    simpa [hu]
  have hpairFirst := projectivePairMap_injective_submodule_outside
    K S p hp (D.E₀ e) D.u₀ hEe
  have hpairTarget : Function.Injective
      (projectivePairMap K (D.u₀ : V) p) := by
    simpa using (projectivePairMap_injective_submodule_outside
      K S p hp D.u₀ 0 hu₀)
  have hEzero : c (projectiveLineChart K (D.E₀ e : V)
      ((D.u₀ : V) + p) hpairFirst (∞ : OnePoint K)).1 = 0 := by
    apply hSzero
    rw [projectiveLineChart_infinity]
    change K ∙ (D.E₀ e : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact (D.E₀ e).property
  have huzero : c (projectiveLineChart K (D.u₀ : V) p
      hpairTarget (∞ : OnePoint K)).1 = 0 := by
    apply hSzero
    rw [projectiveLineChart_infinity]
    change K ∙ (D.u₀ : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact D.u₀.property
  let d := c (coefficientChartPoint K S p hp D.u₀)
  have hfirst : ∀ a : K,
      c (projectiveLineChart K (D.E₀ e : V) ((D.u₀ : V) + p)
        hpairFirst (a : OnePoint K)).1 = d := by
    intro a
    have h := D.nonzeroLayers 1 one_ne_zero (a • e) 0 0 0
    simpa [d, coefficientChartPoint, map_smul, projectiveLineChart_coe,
      add_assoc] using h
  have htarget : ∀ a : K, a ≠ 0 →
      c (projectiveLineChart K (D.u₀ : V) p
        hpairTarget (a : OnePoint K)).1 = d := by
    intro a ha
    simpa [d, coefficientChartPoint, projectiveLineChart_coe] using
      D.crossNonzeroLayers a ha
  refine
    { sliceValue := d
      sliceValue_mem := constantAffineLine_value_zero_or_invCard
        K hbool hc (D.E₀ e : V) ((D.u₀ : V) + p)
          hpairFirst d hEzero hfirst
      isolationLine := projectiveLineOfPair K (D.u₀ : V) p hpairTarget
      point_mem := ?_
      remainder_eq := ?_ }
  · simpa [projectiveLineChart_coe] using
      (projectiveLineChart K (D.u₀ : V) p hpairTarget
        ((0 : K) : OnePoint K)).2
  · simpa [projectiveLineChart_coe] using
      (lineRemainder_eq_card_sub_one_mul_of_chart K hc
        (D.u₀ : V) p hpairTarget d huzero htarget)

/-- Exact API gap in the current Ramsey conclusion: its clauses do not
compare distinct nonzero scalar layers. -/
def CrossNonzeroLayerConclusion
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (c : Point K V → ℝ) (u : S) : Prop :=
  ∀ α : K, α ≠ 0 →
    c (coefficientChartPoint K S p hp (α • u)) =
      c (coefficientChartPoint K S p hp u)

/-- The complete `r=1` chart already suffices for the prescribed target;
cross-layer uniformity is derived by the intermediate line through
`[u₀]` and `[t+p]`. -/
noncomputable def CompleteCoefficientAffineChartOneData.prescribedIsolationWitness
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (D : CompleteCoefficientAffineChartOneData K S p hp c)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0) :
    AffineFlatIsolationWitness K V c
      (Projectivization.mk K p (fun h ↦ hp (h.symm ▸ S.zero_mem))) := by
  let e : Fin 1 → K := fun _ ↦ 1
  have he : e ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hEe : D.E₀ e ≠ 0 := fun h ↦
    he (D.injective (h.trans (map_zero D.E₀).symm))
  have hu : D.u₀ ≠ 0 := by
    intro hu
    apply D.transverse
    exact ⟨0, by simpa [hu]⟩
  let layerValue : K → ℝ := fun a ↦
    c (coefficientChartPoint K S p hp (a • D.u₀ + D.t))
  have hlayerValue : ∀ a, layerValue a = 0 ∨
      layerValue a = 1 / (Nat.card K : ℝ) := by
    intro a
    have hpair := projectivePairMap_injective_submodule_outside
      K S p hp (D.E₀ e) (a • D.u₀ + D.t) hEe
    apply constantAffineLine_value_zero_or_invCard K hbool hc
      (D.E₀ e : V) (((a • D.u₀ + D.t : S) : V) + p) hpair
      (layerValue a)
    · apply hSzero
      rw [projectiveLineChart_infinity]
      change K ∙ (D.E₀ e : V) ≤ S
      rw [Submodule.span_singleton_le_iff_mem]
      exact (D.E₀ e).property
    · intro b
      by_cases ha : a = 0
      · subst a
        have h := D.zeroLayer (b • e) 0
        simpa [layerValue, coefficientChartPoint, map_smul,
          projectiveLineChart_coe, add_comm, add_left_comm, add_assoc] using h
      · have h := D.nonzeroLayers a ha (b • e) 0 1 1
        simpa [layerValue, coefficientChartPoint, map_smul,
          projectiveLineChart_coe, add_comm, add_left_comm, add_assoc] using h
  have hpairCross := projectivePairMap_injective_submodule_outside
    K S p hp D.u₀ D.t hu
  have hcrossSum : (∑ a, layerValue a) = 0 ∨
      (∑ a, layerValue a) = 1 := by
    let L := projectiveLineOfPair K (D.u₀ : V) ((D.t : V) + p) hpairCross
    have hline : f L = ∑ a, layerValue a := by
      calc
        f L = ∑ q : Point K V, c q * pointIndicator K V q L := hc L
        _ = c (projectiveLineChart K (D.u₀ : V) ((D.t : V) + p)
              hpairCross (∞ : OnePoint K)).1 +
            ∑ a : K, c (projectiveLineChart K (D.u₀ : V)
              ((D.t : V) + p) hpairCross (a : OnePoint K)).1 :=
          sum_pointIndicator_projectiveLineOfPair K _ _ hpairCross c
        _ = ∑ a, layerValue a := by
          have hzero : c (projectiveLineChart K (D.u₀ : V)
              ((D.t : V) + p) hpairCross (∞ : OnePoint K)).1 = 0 := by
            apply hSzero
            rw [projectiveLineChart_infinity]
            change K ∙ (D.u₀ : V) ≤ S
            rw [Submodule.span_singleton_le_iff_mem]
            exact D.u₀.property
          rw [hzero, zero_add]
          apply Finset.sum_congr rfl
          intro a _
          simp [layerValue, coefficientChartPoint, projectiveLineChart_coe,
            add_comm, add_left_comm, add_assoc]
    simpa [hline] using hbool L
  have huniform := zero_or_invCard_family_uniform K layerValue
    hlayerValue hcrossSum
  let d := c (coefficientChartPoint K S p hp D.u₀)
  have hdmem : d = 0 ∨ d = 1 / (Nat.card K : ℝ) := by
    have hlink := D.nonzeroLayers 1 one_ne_zero 0 0 0 1
    have hlink' : d = layerValue 1 := by
      simpa [d, layerValue, add_comm, add_left_comm, add_assoc] using hlink
    rcases huniform with hall | hall
    · left
      have := hall 1
      exact hlink'.trans this
    · right
      have := hall 1
      exact hlink'.trans this
  have hpairTarget : Function.Injective (projectivePairMap K (D.u₀ : V) p) := by
    simpa using (projectivePairMap_injective_submodule_outside
      K S p hp D.u₀ 0 hu)
  refine
    { sliceValue := d
      sliceValue_mem := hdmem
      isolationLine := projectiveLineOfPair K (D.u₀ : V) p hpairTarget
      point_mem := by
        simpa [projectiveLineChart_coe] using
          (projectiveLineChart K (D.u₀ : V) p hpairTarget
            ((0 : K) : OnePoint K)).2
      remainder_eq := ?_ }
  have hrem := lineRemainder_eq_card_sub_one_mul_of_chart K hc
    (D.u₀ : V) p hpairTarget d
  have hinf : c (projectiveLineChart K (D.u₀ : V) p hpairTarget
      (∞ : OnePoint K)).1 = 0 := by
    apply hSzero
    rw [projectiveLineChart_infinity]
    change K ∙ (D.u₀ : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact D.u₀.property
  simpa [projectiveLineChart_coe] using hrem hinf (by
    intro a ha
    have hlink := D.nonzeroLayers a ha 0 0 0 1
    have hlink' : c (coefficientChartPoint K S p hp (a • D.u₀)) =
        layerValue a := by
      simpa [layerValue, add_comm, add_left_comm, add_assoc] using hlink
    have hlinkOne := D.nonzeroLayers 1 one_ne_zero 0 0 0 1
    have hdLayer : d = layerValue 1 := by
      simpa [d, layerValue, add_comm, add_left_comm, add_assoc] using hlinkOne
    rcases huniform with hall | hall
    · have h0 := hall a
      have h1 := hall 1
      have htarget : c (coefficientChartPoint K S p hp (a • D.u₀)) = d :=
        (hlink'.trans (h0.trans h1.symm)).trans hdLayer.symm
      simpa [d, layerValue, coefficientChartPoint, projectiveLineChart_coe,
        add_comm, add_left_comm, add_assoc] using htarget
    · have h0 := hall a
      have h1 := hall 1
      have htarget : c (coefficientChartPoint K S p hp (a • D.u₀)) = d :=
        (hlink'.trans (h0.trans h1.symm)).trans hdLayer.symm
      simpa [d, layerValue, coefficientChartPoint, projectiveLineChart_coe,
        add_comm, add_left_comm, add_assoc] using htarget)

end GrassmannDegreeOne.GeneralQ
