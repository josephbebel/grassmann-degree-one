import GrassmannDegreeOne.Binary

/-!
# Intrinsic bridge for the binary base case

This file separates the finite `PG(3,2)` calculation from its transport to
the intrinsic Grassmannian.  The point normalization is coordinate-free:
over `ZMod 2` every projective point has a unique nonzero vector
representative.  The remaining finite task is to enumerate the two- and
three-dimensional subspaces and verify incidence for the resulting charts.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

/-- The canonical representative chosen by projectivization.  Over `ZMod 2`
there is no nontrivial scalar ambiguity. -/
noncomputable def normalizedPointVector (p : Point4) : V4 := p.rep

theorem normalizedPointVector_ne_zero (p : Point4) :
    normalizedPointVector p ≠ 0 :=
  p.rep_nonzero

theorem mk_normalizedPointVector (p : Point4) :
    Projectivization.mk (ZMod 2) (normalizedPointVector p)
      (normalizedPointVector_ne_zero p) = p :=
  p.mk_rep

/-- The point part of the chart has the expected cardinality.  This is the
cardinality calculation underlying a future explicit `Point4 ≃ Fin 15`
normalization; incidence still requires the coordinate encoding itself. -/
def PointChartCardinality : Prop := Nat.card Point4 = 15

theorem pointChartCardinality : PointChartCardinality := by
  unfold PointChartCardinality
  have hfin : Module.finrank (ZMod 2) V4 = 4 :=
    Module.finrank_fin_fun (ZMod 2)
  rw [Projectivization.card_of_finrank (ZMod 2) V4 hfin]
  norm_num [Nat.card_zmod, Finset.sum_range_succ]

/-- A cardinality-level point chart.  The incidence chart used below will
replace this arbitrary equivalence by the explicit normalized-vector
encoding. -/
noncomputable def pointCardEquiv : Point4 ≃ PG4Index :=
  Finite.equivFinOfCardEq pointChartCardinality

/-- The two elementary line-sum identities needed to turn encoded
coefficient patterns into intrinsic trivial functions.  They are stated
separately from `PG4Chart`: they can be proved by bounded checks after the
incidence-preserving chart has been constructed. -/
structure ChartTransportLaws (chart : PG4Chart) : Prop where
  pointPattern : ∀ (p : Point4) (L : Line4),
    (∑ q ∈ (chart.lineEquiv L).points,
      if q = chart.pointEquiv p then (1 : ℝ) else 0) =
      GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p L
  planePattern : ∀ (H : Plane4) (L : Line4),
    (∑ q ∈ (chart.lineEquiv L).points,
      if pg4Incident q (chart.planeEquiv H) then (0 : ℝ) else 1 / 2) =
      1 - hyperplaneIndicator H L

private theorem line_le_plane_of_chart (chart : PG4Chart)
    (L : Line4) (H : Plane4)
    (hall : ∀ q ∈ (chart.lineEquiv L).points,
      pg4Incident q (chart.planeEquiv H) = true) : L.1 ≤ H.1 := by
  intro x hxL
  by_cases hx : x = 0
  · simpa [hx]
  · let p : Point4 := Projectivization.mk (ZMod 2) x hx
    have hpL : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 := by
      rw [GrassmannDegreeOne.memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hxL
    have hpEncoded : chart.pointEquiv p ∈ (chart.lineEquiv L).points :=
      (chart.point_mem_line p L).mp hpL
    have hpH : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 :=
      (chart.point_mem_plane p H).mpr (hall _ hpEncoded)
    rw [GrassmannDegreeOne.memSubspace, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem] at hpH
    exact hpH

/-- Incidence preservation already forces the two elementary line-sum laws;
no additional finite certificate is needed once a `PG4Chart` is available. -/
theorem chartTransportLaws (chart : PG4Chart) : ChartTransportLaws chart := by
  classical
  constructor
  · intro p L
    by_cases hp : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1
    · have hp' : chart.pointEquiv p ∈ (chart.lineEquiv L).points :=
        (chart.point_mem_line p L).mp hp
      simp [GrassmannDegreeOne.pointIndicator, hp, hp']
    · have hp' : chart.pointEquiv p ∉ (chart.lineEquiv L).points :=
        fun h ↦ hp ((chart.point_mem_line p L).mpr h)
      simp [GrassmannDegreeOne.pointIndicator, hp, hp']
  · intro H L
    let E := chart.lineEquiv L
    let h := chart.planeEquiv H
    by_cases hLH : L.1 ≤ H.1
    · have hall : ∀ q ∈ E.points, pg4Incident q h = true := by
        intro q hq
        let p : Point4 := chart.pointEquiv.symm q
        have hpL : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 :=
          (chart.point_mem_line p L).mpr (by simpa [E, p] using hq)
        have hpH : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 :=
          hpL.trans hLH
        simpa [h, p] using (chart.point_mem_plane p H).mp hpH
      have hsum : (∑ q ∈ E.points,
          if pg4Incident q h then (0 : ℝ) else 1 / 2) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        simp [hall q hq]
      simpa [E, h, hyperplaneIndicator, hLH] using hsum
    · obtain ⟨q, hqE, hqH⟩ := encoded_line_meets_plane E h
      have hunique : ∀ x ∈ E.points, pg4Incident x h = true → x = q := by
        intro x hxE hxH
        by_contra hxq
        have hall := encoded_line_in_plane_of_pair E h q x
          (Ne.symm hxq) hqE hxE hqH hxH
        exact hLH (line_le_plane_of_chart chart L H (by simpa [E, h] using hall))
      obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := Finset.card_eq_three.mp E.card
      have hqabc : q = a ∨ q = b ∨ q = c := by
        have hqE' : q ∈ E.points := by simpa using hqE
        rw [hE] at hqE'
        simpa using hqE'
      rcases hqabc with rfl | rfl | rfl
      · have hbH : pg4Incident b h = false := Bool.eq_false_of_not_eq_true fun hbH ↦
          hab (hunique b (by simp [hE]) hbH).symm
        have hcH : pg4Incident c h = false := Bool.eq_false_of_not_eq_true fun hcH ↦
          hac (hunique c (by simp [hE]) hcH).symm
        rw [hE]
        dsimp [h] at hqH hbH hcH
        norm_num [hyperplaneIndicator, hLH, hqH, hbH, hcH, hab, hac, hbc]
      · have haH : pg4Incident a h = false := Bool.eq_false_of_not_eq_true fun haH ↦
          hab (hunique a (by simp [hE]) haH)
        have hcH : pg4Incident c h = false := Bool.eq_false_of_not_eq_true fun hcH ↦
          hbc (hunique c (by simp [hE]) hcH).symm
        rw [hE]
        dsimp [h] at haH hqH hcH
        norm_num [hyperplaneIndicator, hLH, haH, hqH, hcH, hab, hac, hbc]
      · have haH : pg4Incident a h = false := Bool.eq_false_of_not_eq_true fun haH ↦
          hac (hunique a (by simp [hE]) haH)
        have hbH : pg4Incident b h = false := Bool.eq_false_of_not_eq_true fun hbH ↦
          hbc (hunique b (by simp [hE]) hbH)
        rw [hE]
        dsimp [h] at haH hbH hqH
        norm_num [hyperplaneIndicator, hLH, haH, hbH, hqH, hab, hac, hbc]

/-- An intrinsic degree-one expansion after transporting its coefficients to
the executable point chart.  The rationality of the coefficients is exactly
what the Fano-plane coefficient formula will supply. -/
def EncodedCoefficientExpansion (chart : PG4Chart)
    (f : Line4 → ℝ) (c : PG4Index → ℚ) : Prop :=
  ∀ L, f L = ∑ q ∈ (chart.lineEquiv L).points, (c q : ℝ)

/-- The output required from the local Fano-plane analysis before the
already-proved explicit Step 2 can be invoked. -/
structure CPlusCoefficientData (chart : PG4Chart) (f : Line4 → ℝ) where
  coefficient : PG4Index → ℚ
  inCPlus : ∀ p, InCPlus (coefficient p)
  lineBoolean : ∀ r s, r ≠ s →
    (∑ p ∈ pg4LinePoints r s, coefficient p) = 0 ∨
    (∑ p ∈ pg4LinePoints r s, coefficient p) = 1
  expansion : EncodedCoefficientExpansion chart f coefficient

theorem CPlusCoefficientData.pattern {chart : PG4Chart} {f : Line4 → ℝ}
    (D : CPlusCoefficientData chart f) :
    IsCPlusPattern D.coefficient :=
  explicitStep2 D.coefficient D.inCPlus D.lineBoolean

/-- The four encoded coefficient patterns give precisely four pairs among
the eight intrinsic trivial functions (the complements account for the
second member of each pair). -/
theorem encodedPattern_isTrivial (chart : PG4Chart)
    (laws : ChartTransportLaws chart) (f : Line4 → ℝ)
    (c : PG4Index → ℚ) (hexp : EncodedCoefficientExpansion chart f c)
    (hpattern : IsCPlusPattern c) : IsTrivial f := by
  classical
  rcases hpattern with hzero | hone | hplane | hexception
  · left
    funext L
    rw [hexp]
    simp [hzero]
  · right; right; left
    obtain ⟨p₀, hp₀, hrest⟩ := hone
    let p : Point4 := chart.pointEquiv.symm p₀
    refine ⟨p, Or.inl ?_⟩
    funext L
    rw [hexp]
    calc
      (∑ q ∈ (chart.lineEquiv L).points, (c q : ℝ)) =
          ∑ q ∈ (chart.lineEquiv L).points,
            if q = chart.pointEquiv p then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hq₀ : q = p₀
        · subst q
          simp [p, hp₀]
        · have hqp : q ≠ chart.pointEquiv p := by simpa [p]
          simp [hqp, hrest q hq₀]
      _ = GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p L :=
        laws.pointPattern p L
  · right; right; right; left
    obtain ⟨H₀, hH₀⟩ := hplane
    let H : Plane4 := chart.planeEquiv.symm H₀
    refine ⟨H, Or.inr ?_⟩
    funext L
    rw [hexp]
    calc
      (∑ q ∈ (chart.lineEquiv L).points, (c q : ℝ)) =
          ∑ q ∈ (chart.lineEquiv L).points,
            if pg4Incident q (chart.planeEquiv H) then (0 : ℝ) else 1 / 2 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hH₀ q]
        by_cases hqH : pg4Incident q H₀ = true <;> simp [H, hqH]
      _ = 1 - hyperplaneIndicator H L := laws.planePattern H L
  · right; right; right; right
    obtain ⟨H₀, p₀, hpH, hp₀, hrest⟩ := hexception
    let H : Plane4 := chart.planeEquiv.symm H₀
    let p : Point4 := chart.pointEquiv.symm p₀
    refine ⟨p, H, ?_, ?_⟩
    · intro hpSub
      have hpInc := (chart.point_mem_plane p H).mp hpSub
      exact hpH (by simpa [p, H] using hpInc)
    · right
      funext L
      rw [hexp]
      have hcoeff : ∀ q,
          (c q : ℝ) =
            (if pg4Incident q (chart.planeEquiv H) then (0 : ℝ) else 1 / 2) -
              (if q = chart.pointEquiv p then 1 else 0) := by
        intro q
        by_cases hq₀ : q = p₀
        · subst q
          rw [hp₀]
          simp [p, H, hpH]
          norm_num
        · have hqp : q ≠ chart.pointEquiv p := by simpa [p]
          rw [hrest q hq₀]
          by_cases hqH : pg4Incident q H₀ = true <;> simp [hqp, H, hqH]
      simp_rw [hcoeff, Finset.sum_sub_distrib]
      rw [laws.planePattern H L, laws.pointPattern p L]
      change 1 - hyperplaneIndicator H L -
          GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p L =
        1 - GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p L -
          hyperplaneIndicator H L
      ring

theorem CPlusCoefficientData.isTrivial {chart : PG4Chart}
    (laws : ChartTransportLaws chart) {f : Line4 → ℝ}
    (D : CPlusCoefficientData chart f) : IsTrivial f :=
  encodedPattern_isTrivial chart laws f D.coefficient D.expansion D.pattern

/-- Precisely isolated remaining construction target.  Once this and the
Fano-to-`CPlusCoefficientData` transport are supplied, Proposition 5.1 is a
short composition of the theorems above. -/
def HasIntrinsicBinaryBridge : Prop :=
  ∃ chart : PG4Chart, ChartTransportLaws chart

end GrassmannDegreeOne.Binary
