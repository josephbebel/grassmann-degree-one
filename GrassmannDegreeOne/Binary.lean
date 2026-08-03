import GrassmannDegreeOne.Basic
import GrassmannDegreeOne.BinaryFinite
import GrassmannDegreeOne.BinaryGeometryFinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# The binary base case

The intrinsic statement of Proposition 5.1 and its symbolic proof live here.
Executable Fano-plane and `PG(3,2)` models are staged separately in
`BinaryFinite`, so downstream edits do not repeatedly rebuild native
certificates.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

private lemma card_filter_bool {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Bool) :
    (Finset.univ.filter fun x ↦ p x = true).card =
      ∑ x : α, if p x then 1 else 0 := by
  classical
  rw [Finset.card_filter]

/-- The symbolic form of the paper's `7N = 15·4` argument. -/
theorem pg4_no_four_in_every_plane : NoFourEveryPlaneProperty := by
  rintro ⟨marked, hfour⟩
  let N := (Finset.univ.filter fun p ↦ marked p = true).card
  have hcount : 7 * N = 60 := by
    calc
      7 * N = ∑ p : PG4Index, if marked p then 7 else 0 := by
        change 7 * (Finset.univ.filter fun p ↦ marked p = true).card = _
        rw [card_filter_bool, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        cases marked p <;> rfl
      _ = ∑ p : PG4Index,
          if marked p then
            (Finset.univ.filter fun r ↦ pg4Incident p r).card else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [pg4_point_degree]
      _ = ∑ p : PG4Index, ∑ r : PG4Index,
          if pg4Incident p r && marked p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : marked p = true
        · simpa only [hp, if_true, Bool.and_true] using
            card_filter_bool (fun r : PG4Index ↦ pg4Incident p r)
        · have hp' : marked p = false := Bool.eq_false_of_not_eq_true hp
          simp [hp']
      _ = ∑ r : PG4Index, ∑ p : PG4Index,
          if pg4Incident p r && marked p then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ r : PG4Index,
          (Finset.univ.filter fun p ↦ pg4Incident p r && marked p).card := by
        apply Finset.sum_congr rfl
        intro r _
        exact (card_filter_bool
          (fun p : PG4Index ↦ pg4Incident p r && marked p)).symm
      _ = ∑ _r : PG4Index, 4 := by
        apply Finset.sum_congr rfl
        intro r _
        exact hfour r
      _ = 60 := by norm_num
  omega

/-- The arithmetic line certificate globalizes to the required subspace
dichotomy once the purely geometric blocking-subspace lemma is available. -/
theorem cplus_zset_dichotomy (hblock : BlockingSubspaceProperty)
    (code : PG4Index → CPlusCoeff)
    (hline : ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1) :
    (∀ p, (code p).inZ = true) ∨
      ∃ H, ∀ p, (code p).inZ = pg4Incident p H := by
  apply hblock (fun p ↦ (code p).inZ)
  intro r s hrs
  obtain ⟨a, b, c, hab, hac, hbc, hL⟩ :=
    Finset.card_eq_three.mp (pg4_line_card hrs)
  have hsum := hline r s hrs
  rw [hL] at hsum ⊢
  simp [hab, hac, hbc] at hsum ⊢
  have hz := cplus_line_z_count (code a) (code b) (code c)
    (by simpa [add_assoc] using hsum)
  have hcard :
      ({p ∈ {a, b, c} | (code p).inZ = true} : Finset PG4Index).card =
        ([code a, code b, code c].filter CPlusCoeff.inZ).length := by
    have ha_not : a ∉ ({b, c} : Finset PG4Index) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset PG4Index) := by simp [hbc]
    rw [Finset.card_filter]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
    cases ha : (code a).inZ <;> cases hb : (code b).inZ <;>
      cases hc : (code c).inZ <;>
      simp only [ha, hb, hc, if_false, if_true, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil] <;> norm_num
  rw [hcard]
  exact hz

/-! ### Symbolic proof of the blocking-subspace property -/

private lemma marked_on_line_nonempty
    (marked : PG4Index → Bool)
    (hline : ∀ r s, r ≠ s →
      ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 1 ∨
      ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 3)
    (L : EncodedLine) :
    ∃ p ∈ L.points, marked p = true := by
  have hc := hline L.1.1 L.1.2 L.2
  change (L.points.filter fun p ↦ marked p = true).card = 1 ∨
    (L.points.filter fun p ↦ marked p = true).card = 3 at hc
  have hpos : 0 < (L.points.filter fun p ↦ marked p = true).card := by
    rcases hc with hc | hc <;> omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

private lemma marked_line_closed
    (marked : PG4Index → Bool)
    (hline : ∀ r s, r ≠ s →
      ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 1 ∨
      ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 3)
    (L : EncodedLine) {p q : PG4Index}
    (hpL : p ∈ L.points) (hqL : q ∈ L.points) (hpq : p ≠ q)
    (hp : marked p = true) (hq : marked q = true) :
    ∀ x ∈ L.points, marked x = true := by
  have hc := hline L.1.1 L.1.2 L.2
  change (L.points.filter fun x ↦ marked x = true).card = 1 ∨
    (L.points.filter fun x ↦ marked x = true).card = 3 at hc
  have hpF : p ∈ L.points.filter fun x ↦ marked x = true := by simp [hpL, hp]
  have hqF : q ∈ L.points.filter fun x ↦ marked x = true := by simp [hqL, hq]
  rcases hc with hc | hc
  · have : 2 ≤ (L.points.filter fun x ↦ marked x = true).card := by
      have hsub : ({p, q} : Finset PG4Index) ⊆
          L.points.filter fun x ↦ marked x = true := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro hpF hqF
      simpa [hpq] using Finset.card_le_card hsub
    omega
  · have heq : (L.points.filter fun x ↦ marked x = true) = L.points := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [hc, L.card]
    intro x hx
    have : x ∈ L.points.filter fun x ↦ marked x = true := heq.symm ▸ hx
    exact (Finset.mem_filter.mp this).2

/-- Closure under projective lines plus meeting every line forces the marked
set to be either a plane or the whole of `PG(3,2)`. -/
theorem blockingSubspaceProperty_of_geometry (G : BlockingGeometry) :
    BlockingSubspaceProperty := by
  intro marked hline
  let L₀ : EncodedLine := ⟨(0, 1), by norm_num⟩
  obtain ⟨p, hpL₀, hp⟩ := marked_on_line_nonempty marked hline L₀
  obtain ⟨M, hpM⟩ := G.lineAvoidingPoint p
  obtain ⟨q, hqM, hq⟩ := marked_on_line_nonempty marked hline M
  have hpq : p ≠ q := by intro h; subst q; exact hpM hqM
  obtain ⟨L, hpL, hqL⟩ := G.pairLine p q hpq
  have hLmarked := marked_line_closed marked hline L hpL hqL hpq hp hq
  obtain ⟨K, hLK⟩ := G.skewLine L
  obtain ⟨r, hrK, hr⟩ := marked_on_line_nonempty marked hline K
  have hrL : r ∉ L.points := by
    intro hrL
    exact Finset.disjoint_left.mp hLK hrL hrK
  obtain ⟨H, hrH, hLH, hspanH⟩ := G.spanLinePoint L r hrL
  have hHmarked : ∀ x, pg4Incident x H = true → marked x = true := by
    intro x hxH
    rcases hspanH x hxH with hxL | ⟨N, hrN, hxN, s, hsL, hsN⟩
    · exact hLmarked x hxL
    · have hrs : r ≠ s := by intro h; subst s; exact hrL hsL
      exact marked_line_closed marked hline N hrN hsN hrs hr (hLmarked s hsL) x hxN
  by_cases hout : ∃ t, marked t = true ∧ pg4Incident t H = false
  · left
    obtain ⟨t, ht, htH⟩ := hout
    intro x
    rcases G.spanPlanePoint H t htH x with hxH | ⟨N, htN, hxN, s, hsN, hsH⟩
    · exact hHmarked x hxH
    · have hts : t ≠ s := by intro h; subst s; simp [htH] at hsH
      exact marked_line_closed marked hline N htN hsN hts ht (hHmarked s hsH) x hxN
  · right
    refine ⟨H, ?_⟩
    intro x
    by_cases hx : marked x = true
    · have hxH : pg4Incident x H = true := by
        by_contra h
        have hxHf := Bool.eq_false_of_not_eq_true h
        exact hout ⟨x, hx, hxHf⟩
      rw [hx, hxH]
    · have hxF := Bool.eq_false_of_not_eq_true hx
      have hxH : pg4Incident x H = false := by
        by_contra h
        have hxHt : pg4Incident x H = true := Bool.eq_true_of_not_eq_false h
        exact hx (hHmarked x hxHt)
      rw [hxF, hxH]

theorem blockingSubspaceProperty : BlockingSubspaceProperty :=
  blockingSubspaceProperty_of_geometry canonicalBlockingGeometry

theorem cplus_zset_dichotomy' (code : PG4Index → CPlusCoeff)
    (hline : ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1) :
    (∀ p, (code p).inZ = true) ∨
      ∃ H, ∀ p, (code p).inZ = pg4Incident p H :=
  cplus_zset_dichotomy blockingSubspaceProperty code hline

/-- Once the two coefficient cases are discharged, the rational Step-2
statement follows by choosing one of the four coefficient codes pointwise. -/
theorem explicitStep2_of_code_cases
    (hall : AllZCodeClassification) (hplane : PlaneZCodeClassification) :
    ExplicitStep2 := by
  intro c hc hline
  classical
  choose code hcode using fun p ↦ exists_cplusCoeff (c p) (hc p)
  have hlineCode : ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1 := by
    intro r s hrs
    simpa only [hcode] using hline r s hrs
  have hpattern : IsCPlusPattern (fun p ↦ (code p).value) := by
    rcases cplus_zset_dichotomy' code hlineCode with hallZ | ⟨H, hplaneZ⟩
    · exact hall code hallZ hlineCode
    · exact hplane code H hplaneZ hlineCode
  simpa only [hcode] using hpattern

private lemma cplusCoeff_eq_zero_or_one (a : CPlusCoeff) (ha : a.inZ = true) :
    a = .zero ∨ a = .one := by
  cases a <;> simp [CPlusCoeff.inZ] at ha ⊢

private lemma allZ_no_two_ones (code : PG4Index → CPlusCoeff)
    (hZ : ∀ p, (code p).inZ = true)
    (hline : ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1)
    {p q : PG4Index} (hpq : p ≠ q) :
    ¬(code p = .one ∧ code q = .one) := by
  rintro ⟨hp, hq⟩
  obtain ⟨L, hpL, hqL⟩ := canonicalBlockingGeometry.pairLine p q hpq
  obtain ⟨a, b, d, hab, had, hbd, hL⟩ := Finset.card_eq_three.mp L.card
  have hsum := hline L.1.1 L.1.2 L.2
  change (∑ p ∈ L.points, (code p).value) = 0 ∨
    (∑ p ∈ L.points, (code p).value) = 1 at hsum
  rw [hL] at hpL hqL hsum
  have hno := cplus_line_atMostOne_one (code a) (code b) (code d)
    (hZ a) (hZ b) (hZ d) (by simpa [hab, had, hbd, add_assoc] using hsum)
  simp [hab, had, hbd] at hpL hqL
  rcases hpL with rfl | rfl | rfl <;>
    rcases hqL with rfl | rfl | rfl <;> simp_all

theorem allZCodeClassification : AllZCodeClassification := by
  intro code hZ hline
  by_cases hone : ∃ p, code p = .one
  · obtain ⟨p₀, hp₀⟩ := hone
    right; left
    refine ⟨p₀, by simp [hp₀, CPlusCoeff.value], ?_⟩
    intro p hp
    rcases cplusCoeff_eq_zero_or_one (code p) (hZ p) with hz | ho
    · simp [hz, CPlusCoeff.value]
    · exact False.elim (allZ_no_two_ones code hZ hline hp ⟨ho, hp₀⟩)
  · left
    intro p
    rcases cplusCoeff_eq_zero_or_one (code p) (hZ p) with hz | ho
    · simp [hz, CPlusCoeff.value]
    · exact False.elim (hone ⟨p, ho⟩)

private lemma cplusCoeff_eq_negHalf_or_half (a : CPlusCoeff)
    (ha : a.inZ = false) : a = .negHalf ∨ a = .half := by
  cases a <;> simp [CPlusCoeff.inZ] at ha ⊢

private lemma code_no_two_ones (code : PG4Index → CPlusCoeff)
    (hline : ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1)
    {p q : PG4Index} (hpq : p ≠ q) :
    ¬(code p = .one ∧ code q = .one) := by
  rintro ⟨hp, hq⟩
  obtain ⟨L, hpL, hqL⟩ := canonicalBlockingGeometry.pairLine p q hpq
  obtain ⟨a, b, d, hab, had, hbd, hL⟩ := Finset.card_eq_three.mp L.card
  have hsum := hline L.1.1 L.1.2 L.2
  change (∑ p ∈ L.points, (code p).value) = 0 ∨
    (∑ p ∈ L.points, (code p).value) = 1 at hsum
  rw [hL] at hpL hqL hsum
  have hno := cplus_line_no_two_ones (code a) (code b) (code d)
    (by simpa [hab, had, hbd, add_assoc] using hsum)
  simp [hab, had, hbd] at hpL hqL
  rcases hpL with rfl | rfl | rfl <;>
    rcases hqL with rfl | rfl | rfl <;> simp_all

/-- On a line through an in-plane coefficient `1` which is not contained in
the plane, the line arithmetic forces a coefficient `-1/2`. -/
private lemma external_line_one_forces_negHalf
    (code : PG4Index → CPlusCoeff) (H p : PG4Index)
    (hplaneZ : ∀ q, (code q).inZ = pg4Incident q H)
    (hline : ∀ r s, r ≠ s →
      (∑ q ∈ pg4LinePoints r s, (code q).value) = 0 ∨
      (∑ q ∈ pg4LinePoints r s, (code q).value) = 1)
    (hpH : pg4Incident p H = true) (hp : code p = .one)
    (L : EncodedLine) (hpL : p ∈ L.points)
    (hext : ∃ x ∈ L.points, pg4Incident x H = false) :
    ∃ q ∈ L.points, code q = .negHalf := by
  have hZiff : ∀ q ∈ L.points, (code q).inZ = true ↔ q = p := by
    intro q hqL
    constructor
    · intro hqZ
      have hqH : pg4Incident q H = true := by
        rw [← hplaneZ q]
        exact hqZ
      by_contra hqp
      obtain ⟨x, hxL, hxH⟩ := hext
      have hall := encoded_line_in_plane_of_pair L H p q
        (Ne.symm hqp) hpL hqL hpH hqH
      have := hall x hxL
      simp_all
    · rintro rfl
      rw [hplaneZ q, hpH]
  obtain ⟨a, b, d, hab, had, hbd, hL⟩ := Finset.card_eq_three.mp L.card
  have haL : a ∈ L.points := by rw [hL]; simp
  have hbL : b ∈ L.points := by rw [hL]; simp
  have hdL : d ∈ L.points := by rw [hL]; simp
  have hZa := hZiff a haL
  have hZb := hZiff b hbL
  have hZd := hZiff d hdL
  have hpL' := hpL
  rw [hL] at hpL'
  simp [hab, had, hbd] at hpL'
  have hZfalse : ∀ q ∈ L.points, q ≠ p → (code q).inZ = false := by
    intro q hqL hqp
    cases hqZ : (code q).inZ
    · rfl
    · exact False.elim (hqp ((hZiff q hqL).mp hqZ))
  have hcount :
      ([code a, code b, code d].filter CPlusCoeff.inZ).length = 1 := by
    rcases hpL' with hpa | hpb | hpd
    · subst p
      have haZ : (code a).inZ = true := by simp [hp, CPlusCoeff.inZ]
      have hbZ : (code b).inZ = false := hZfalse b hbL (Ne.symm hab)
      have hdZ : (code d).inZ = false := hZfalse d hdL (Ne.symm had)
      simp only [List.filter]
      rw [haZ, hbZ, hdZ]
      rfl
    · subst p
      have hbZ : (code b).inZ = true := by simp [hp, CPlusCoeff.inZ]
      have haZ : (code a).inZ = false := hZfalse a haL hab
      have hdZ : (code d).inZ = false := hZfalse d hdL (Ne.symm hbd)
      simp only [List.filter]
      rw [haZ, hbZ, hdZ]
      rfl
    · subst p
      have hdZ : (code d).inZ = true := by simp [hp, CPlusCoeff.inZ]
      have haZ : (code a).inZ = false := hZfalse a haL had
      have hbZ : (code b).inZ = false := hZfalse b hbL hbd
      simp only [List.filter]
      rw [haZ, hbZ, hdZ]
      rfl
  have hsum := hline L.1.1 L.1.2 L.2
  change (∑ q ∈ L.points, (code q).value) = 0 ∨
    (∑ q ∈ L.points, (code q).value) = 1 at hsum
  rw [hL] at hsum
  have hneg := cplus_line_one_forces_negHalf (code a) (code b) (code d)
    hcount (by
      rcases hpL' with hpa | hpb | hpd
      · exact Or.inl (by simpa [hpa] using hp)
      · exact Or.inr (Or.inl (by simpa [hpb] using hp))
      · exact Or.inr (Or.inr (by simpa [hpd] using hp)))
    (by simpa [hab, had, hbd, add_assoc] using hsum)
  rw [hL]
  rcases hneg with ha | hb | hd
  · exact ⟨a, by simp, ha⟩
  · exact ⟨b, by simp, hb⟩
  · exact ⟨d, by simp, hd⟩

/-- Two coefficients `-1/2` force a coefficient `1` at the third point of
their joining line. -/
private lemma line_two_negHalf_force_one
    (code : PG4Index → CPlusCoeff)
    (hline : ∀ r s, r ≠ s →
      (∑ q ∈ pg4LinePoints r s, (code q).value) = 0 ∨
      (∑ q ∈ pg4LinePoints r s, (code q).value) = 1)
    (L : EncodedLine) {p q : PG4Index} (hpq : p ≠ q)
    (hpL : p ∈ L.points) (hqL : q ∈ L.points)
    (hp : code p = .negHalf) (hq : code q = .negHalf) :
    ∃ t ∈ L.points, code t = .one := by
  obtain ⟨a, b, d, hab, had, hbd, hL⟩ := Finset.card_eq_three.mp L.card
  have hsum := hline L.1.1 L.1.2 L.2
  change (∑ q ∈ L.points, (code q).value) = 0 ∨
    (∑ q ∈ L.points, (code q).value) = 1 at hsum
  rw [hL] at hpL hqL hsum ⊢
  simp [hab, had, hbd] at hpL hqL hsum ⊢
  have hforce := cplus_line_two_neg_force_one (code a) (code b) (code d)
    (by simpa [add_assoc] using hsum)
  rcases hpL with rfl | rfl | rfl <;>
    rcases hqL with rfl | rfl | rfl <;> simp_all

theorem planeZCodeClassification : PlaneZCodeClassification := by
  intro code H hplaneZ hline
  have honeNone : ∀ p, code p ≠ .one := by
    intro p hp
    have hpH : pg4Incident p H = true := by
      rw [← hplaneZ p, hp, CPlusCoeff.inZ]
    obtain ⟨L, M, hpL, hpM, hLext, hMext, hLM⟩ :=
      encoded_two_external_lines H p hpH
    obtain ⟨r, hrL, hr⟩ :=
      external_line_one_forces_negHalf code H p hplaneZ hline hpH hp L hpL hLext
    obtain ⟨s, hsM, hs⟩ :=
      external_line_one_forces_negHalf code H p hplaneZ hline hpH hp M hpM hMext
    have hrp : r ≠ p := by intro h; subst r; simp_all
    have hsp : s ≠ p := by intro h; subst s; simp_all
    have hrs : r ≠ s := by
      intro h; subst s
      have hrI : r ∈ L.points ∩ M.points := by simp [hrL, hsM]
      rw [hLM] at hrI
      simp at hrI
      exact hrp hrI
    obtain ⟨N, hrN, hsN⟩ := canonicalBlockingGeometry.pairLine r s hrs
    obtain ⟨t, htN, ht⟩ :=
      line_two_negHalf_force_one code hline N hrs hrN hsN hr hs
    have htp : t = p := by
      by_contra htp
      exact code_no_two_ones code hline htp ⟨ht, hp⟩
    subst t
    have hNL : N.points = L.points :=
      encoded_unique_line N L (Ne.symm hrp) htN hrN hpL hrL
    have hNM : N.points = M.points :=
      encoded_unique_line N M (Ne.symm hsp) htN hsN hpM hsM
    obtain ⟨x, hxL, hxH⟩ := hLext
    have hxM : x ∈ M.points := by rw [← hNM, hNL]; exact hxL
    have hxI : x ∈ L.points ∩ M.points := by simp [hxL, hxM]
    rw [hLM] at hxI
    have hxp : x = p := by simpa using hxI
    subst x
    simp [hpH] at hxH
  have hnegUnique : ∀ {p q}, p ≠ q →
      ¬(code p = .negHalf ∧ code q = .negHalf) := by
    intro p q hpq
    rintro ⟨hp, hq⟩
    obtain ⟨L, hpL, hqL⟩ := canonicalBlockingGeometry.pairLine p q hpq
    obtain ⟨t, htL, ht⟩ :=
      line_two_negHalf_force_one code hline L hpq hpL hqL hp hq
    exact honeNone t ht
  by_cases hneg : ∃ p, code p = .negHalf
  · obtain ⟨p₀, hp₀⟩ := hneg
    right; right; right
    refine ⟨H, p₀, ?_, by simp [hp₀, CPlusCoeff.value], ?_⟩
    · intro hp₀H
      have := hplaneZ p₀
      simp [hp₀, CPlusCoeff.inZ, hp₀H] at this
    · intro p hpp₀
      by_cases hpH : pg4Incident p H = true
      · have hpZ : (code p).inZ = true := by rw [hplaneZ p, hpH]
        rcases cplusCoeff_eq_zero_or_one (code p) hpZ with hz | ho
        · simp [hz, hpH, CPlusCoeff.value]
        · exact False.elim (honeNone p ho)
      · have hpHf := Bool.eq_false_of_not_eq_true hpH
        have hpZ : (code p).inZ = false := by rw [hplaneZ p, hpHf]
        rcases cplusCoeff_eq_negHalf_or_half (code p) hpZ with hn | hh
        · exact False.elim (hnegUnique hpp₀ ⟨hn, hp₀⟩)
        · simp [hh, hpHf, CPlusCoeff.value]
  · right; right; left
    refine ⟨H, ?_⟩
    intro p
    by_cases hpH : pg4Incident p H = true
    · have hpZ : (code p).inZ = true := by rw [hplaneZ p, hpH]
      rcases cplusCoeff_eq_zero_or_one (code p) hpZ with hz | ho
      · simp [hz, hpH, CPlusCoeff.value]
      · exact False.elim (honeNone p ho)
    · have hpHf := Bool.eq_false_of_not_eq_true hpH
      have hpZ : (code p).inZ = false := by rw [hplaneZ p, hpHf]
      rcases cplusCoeff_eq_negHalf_or_half (code p) hpZ with hn | hh
      · exact False.elim (hneg ⟨p, hn⟩)
      · simp [hh, hpHf, CPlusCoeff.value]

/-- The complete explicit coefficient classification used in Step 2. -/
theorem explicitStep2 : ExplicitStep2 :=
  explicitStep2_of_code_cases allZCodeClassification planeZCodeClassification

abbrev V4 := Fin 4 → ZMod 2
abbrev Point4 := GrassmannDegreeOne.Point (ZMod 2) V4
abbrev Line4 := GrassmannDegreeOne.Grassmannian (ZMod 2) V4 2
abbrev Plane4 := GrassmannDegreeOne.Grassmannian (ZMod 2) V4 3

/-- An incidence-preserving chart between intrinsic projective geometry and
the executable `PG(3,2)` encoding.  Constructing this chart is the precise
bridge required to transport the finite certificates to Proposition 5.1. -/
structure PG4Chart where
  pointEquiv : Point4 ≃ PG4Index
  planeEquiv : Plane4 ≃ PG4Index
  lineEquiv : Line4 ≃ CanonicalEncodedLine
  point_mem_line : ∀ p L,
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 ↔
      pointEquiv p ∈ (lineEquiv L).points
  point_mem_plane : ∀ p H,
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 ↔
      pg4Incident (pointEquiv p) (planeEquiv H) = true

/-- A Fano chart for the points and lines inside one intrinsic plane. -/
structure FanoChart (A : Plane4) where
  pointEquiv : {p : Point4 //
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p A.1} ≃ FanoPoint
  lineEquiv : {L : Line4 // L.1 ≤ A.1} ≃ FanoLine
  incidence : ∀ p L,
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p.1 L.1.1 ↔
      fanoIncident (pointEquiv p) (lineEquiv L) = true

/-- Exact chart-existence target needed by the intrinsic DOT proof. -/
def HasFiniteGeometryCharts : Prop :=
  Nonempty PG4Chart ∧ ∀ A : Plane4, Nonempty (FanoChart A)

/-- Hyperplanes provide a coordinate-free parametrization of the functions
`y_r`: a line has value one exactly when it lies in the hyperplane `r⊥`. -/
noncomputable def hyperplaneIndicator (H : Plane4) (L : Line4) : ℝ := by
  classical
  exact if L.1 ≤ H.1 then 1 else 0

/-- The eight trivial forms from the paper, specialized to `J₂(4,2)`.
The condition `¬p.submodule ≤ H` is the coordinate-free form of `p ⊥̸ r`. -/
def IsTrivial (f : Line4 → ℝ) : Prop :=
  f = 0 ∨ f = 1 ∨
    (∃ p : Point4,
      f = GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p ∨
        f = 1 - GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p) ∨
    (∃ H : Plane4, f = hyperplaneIndicator H ∨ f = 1 - hyperplaneIndicator H) ∨
    ∃ p : Point4, ∃ H : Plane4, ¬p.submodule ≤ H.1 ∧
      (f = GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p + hyperplaneIndicator H ∨
        f = 1 - GrassmannDegreeOne.pointIndicator (ZMod 2) V4 p - hyperplaneIndicator H)

/-- Proposition 5.1, as a proposition. -/
def DOT : Prop :=
  letI := Fintype.ofFinite Point4
  ∀ f : Line4 → ℝ,
      GrassmannDegreeOne.IsBoolean (ZMod 2) V4 f →
        GrassmannDegreeOne.HasDegreeOne (ZMod 2) V4 f → IsTrivial f

end GrassmannDegreeOne.Binary
