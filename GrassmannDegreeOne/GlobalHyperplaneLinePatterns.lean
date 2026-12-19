import GrassmannDegreeOne.PointwiseFourValueLinePatterns

/-!
# Global incidence consequences in the hyperplane-locus case

This file turns the six pointwise line patterns into the exact global
coefficient placement used in Step 2.  The only geometric input is stated
separately: through a point of a proper projective hyperplane there are two
distinct lines escaping that hyperplane.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace GlobalHyperplaneLinePatterns

open CPlusZeroOneLocus
open FourValueLineTypeBridge
open ProjectivePlaneGeometry
open PointwiseFourValueLinePatterns
open ReflectedFourValueLineMixing

/-- The elementary projective-geometric input needed to exclude a coefficient
`1` on a proper hyperplane. -/
def TwoExternalLinesThroughPointPrinciple : Prop :=
  ∀ (S : Submodule K V) (p : Point K V),
    3 ≤ Module.finrank K V →
    Module.finrank K S + 1 = Module.finrank K V →
    memSubspace K V p S →
    ∃ L M : Grassmannian K V 2,
      L ≠ M ∧
      memSubspace K V p L.1 ∧ memSubspace K V p M.1 ∧
      (∃ r : Point K V, memSubspace K V r L.1 ∧
        ¬memSubspace K V r S) ∧
      (∃ r : Point K V, memSubspace K V r M.1 ∧
        ¬memSubspace K V r S)

omit [Finite K] in
/-- In ambient dimension at least three, a codimension-one subspace has two
distinct escaping lines through each of its projective points. -/
theorem twoExternalLinesThroughPointPrinciple
    [FiniteDimensional K V] :
    TwoExternalLinesThroughPointPrinciple K V := by
  intro S p hV hcodim hpS
  have hSdim : 2 ≤ Module.finrank K S := by omega
  have hpSlt : p.submodule < S := by
    apply lt_of_le_of_ne hpS
    intro heq
    have hdim := congrArg (fun T : Submodule K V => Module.finrank K T) heq
    rw [p.finrank_submodule] at hdim
    omega
  obtain ⟨x, hxS, hxp⟩ := IsConcreteLE.exists_of_lt hpSlt
  have hx0 : x ≠ 0 := by
    intro hx
    subst x
    exact hxp p.submodule.zero_mem
  let q : Point K V := Projectivization.mk K x hx0
  have hqS : memSubspace K V q S := by
    change K ∙ x ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact hxS
  have hpq : p ≠ q := by
    intro hpq
    apply hxp
    have hxq : x ∈ q.submodule := by
      dsimp [q]
      exact Submodule.mem_span_singleton_self x
    rw [← hpq] at hxq
    exact hxq
  have hSlt : Module.finrank K S < Module.finrank K V := by omega
  obtain ⟨y, hy⟩ := S.exists_of_finrank_lt hSlt
  have hyS : y ∉ S := by simpa using hy 1 one_ne_zero
  have hy0 : y ≠ 0 := by
    intro hy0
    subst y
    exact hyS S.zero_mem
  let r : Point K V := Projectivization.mk K y hy0
  have hrS : ¬memSubspace K V r S := by
    intro hrS
    apply hyS
    apply hrS
    dsimp [r]
    exact Submodule.mem_span_singleton_self y
  have hpr : p ≠ r := by
    intro hpr
    apply hrS
    rwa [← hpr]
  have hqr : q ≠ r := by
    intro hqr
    apply hrS
    rwa [← hqr]
  have hxy0 : x + y ≠ 0 := by
    intro hxy
    apply hyS
    have : y = -x := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using hxy
    rw [this]
    exact S.neg_mem hxS
  let s : Point K V := Projectivization.mk K (x + y) hxy0
  have hsN : memSubspace K V s (pairLine K V q r hqr).1 := by
    change K ∙ (x + y) ≤ q.submodule ⊔ r.submodule
    rw [Submodule.span_singleton_le_iff_mem]
    apply (q.submodule ⊔ r.submodule).add_mem
    · apply (le_sup_left : q.submodule ≤ q.submodule ⊔ r.submodule)
      dsimp [q]
      exact Submodule.mem_span_singleton_self x
    · apply (le_sup_right : r.submodule ≤ q.submodule ⊔ r.submodule)
      dsimp [r]
      exact Submodule.mem_span_singleton_self y
  have hsr : s ≠ r := by
    intro hsr
    have hxyr : x + y ∈ r.submodule := by
      rw [← hsr]
      dsimp [s]
      exact Submodule.mem_span_singleton_self (x + y)
    have hyr : y ∈ r.submodule := by
      dsimp [r]
      exact Submodule.mem_span_singleton_self y
    have hxr : x ∈ r.submodule := by
      have := r.submodule.sub_mem hxyr hyr
      simpa using this
    have hqle : q.submodule ≤ r.submodule := by
      dsimp [q]
      rw [Submodule.span_singleton_le_iff_mem]
      exact hxr
    have hqeq : q.submodule = r.submodule :=
      Submodule.eq_of_le_of_finrank_eq hqle
        (q.finrank_submodule.trans r.finrank_submodule.symm)
    exact hqr (Projectivization.submodule_injective hqeq)
  have hqs : q ≠ s := by
    intro hqs
    have hxyq : x + y ∈ q.submodule := by
      rw [hqs]
      dsimp [s]
      exact Submodule.mem_span_singleton_self (x + y)
    have hxq : x ∈ q.submodule := by
      dsimp [q]
      exact Submodule.mem_span_singleton_self x
    have hyq : y ∈ q.submodule := by
      have := q.submodule.sub_mem hxyq hxq
      simpa using this
    exact hyS (hqS hyq)
  have hsS : ¬memSubspace K V s S := by
    intro hsS
    have hN := pairLine_unique K V q s hqs (pairLine K V q r hqr)
      (left_mem_pairLine K V q r hqr) hsN
    have hrN := right_mem_pairLine K V q r hqr
    rw [hN] at hrN
    apply hrS
    exact hrN.trans (sup_le hqS hsS)
  have hps : p ≠ s := by
    intro hps
    apply hsS
    rwa [← hps]
  let L := pairLine K V p r hpr
  let M := pairLine K V p s hps
  refine ⟨L, M, ?_, left_mem_pairLine K V p r hpr,
    left_mem_pairLine K V p s hps,
    ⟨r, right_mem_pairLine K V p r hpr, hrS⟩,
    ⟨s, right_mem_pairLine K V p s hps, hsS⟩⟩
  intro hLM
  have hsL : memSubspace K V s L.1 := by
    rw [hLM]
    exact right_mem_pairLine K V p s hps
  have hN_eq_L := pairLine_unique K V s r hsr L hsL
    (right_mem_pairLine K V p r hpr)
  have hN_eq_pair : pairLine K V q r hqr = pairLine K V s r hsr := by
    apply pairLine_unique K V s r hsr (pairLine K V q r hqr)
    · exact hsN
    · exact right_mem_pairLine K V q r hqr
  have hqL : memSubspace K V q L.1 := by
    rw [hN_eq_L, ← hN_eq_pair]
    exact left_mem_pairLine K V q r hqr
  have hLpq := pairLine_unique K V p q hpq L
    (left_mem_pairLine K V p r hpr) hqL
  have hrL : memSubspace K V r L.1 :=
    right_mem_pairLine K V p r hpr
  rw [hLpq] at hrL
  apply hrS
  exact hrL.trans (sup_le hpS hqS)

omit [Finite K] in
private theorem valueCount_pos_of_point [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) (x : ℚ)
    (p : Point K V) (hpL : memSubspace K V p L.1) (hp : c p = x) :
    0 < valueCount K V c L x := by
  classical
  rw [valueCount, Finset.card_pos]
  exact ⟨⟨p, hpL⟩, by simp [hp]⟩

omit [Finite K] in
private theorem two_le_valueCount_of_two_points [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) (x : ℚ)
    (p r : Point K V) (hpr : p ≠ r)
    (hpL : memSubspace K V p L.1) (hrL : memSubspace K V r L.1)
    (hp : c p = x) (hr : c r = x) :
    2 ≤ valueCount K V c L x := by
  classical
  let pL : ProjectiveLinePoint K V L := ⟨p, hpL⟩
  let rL : ProjectiveLinePoint K V L := ⟨r, hrL⟩
  have hprL : pL ≠ rL := fun h => hpr (congrArg Subtype.val h)
  let values : Finset (ProjectiveLinePoint K V L) :=
    Finset.univ.filter (fun s => c s.1 = x)
  have hsub : ({pL, rL} : Finset (ProjectiveLinePoint K V L)) ⊆ values := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [values, pL, hp]
    · simp [values, rL, hr]
  have hcard := Finset.card_le_card hsub
  simpa [valueCount, values, hprL] using hcard

omit [Finite K] in
private theorem exists_point_of_valueCount_pos [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) (x : ℚ)
    (hpos : 0 < valueCount K V c L x) :
    ∃ p : Point K V, memSubspace K V p L.1 ∧ c p = x := by
  classical
  rw [valueCount, Finset.card_pos] at hpos
  obtain ⟨p, hp⟩ := hpos
  exact ⟨p.1, p.2, by simpa using hp⟩

omit [Finite K] in
/-- Every one of the six patterns contains at most one coefficient `1`. -/
theorem oneCount_le_one [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (L : Grassmannian K V 2) (D : PointwiseLineCertificate K V c L) :
    valueCount K V c L 1 ≤ 1 := by
  have hclass := D.base.arithmetic.classification hK
  rcases hclass with h | h | h | h | h | h
  <;> rcases h with ⟨_, _, hc, _⟩
  <;> rw [D.oneCount_eq, hc]
  <;> omega

omit [Finite K] in
/-- Hence globally there cannot be two distinct coefficients equal to `1`. -/
theorem atMostOne_one [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (D : PointwiseLineCertificateFamily K V c) :
    ∀ p r : Point K V, c p = 1 → c r = 1 → p = r := by
  intro p r hp hr
  by_contra hpr
  let L := pairLine K V p r hpr
  have htwo := two_le_valueCount_of_two_points K V c L 1 p r hpr
    (left_mem_pairLine K V p r hpr) (right_mem_pairLine K V p r hpr) hp hr
  have hone := oneCount_le_one K V hK c L (D.certificate L)
  omega

omit [Finite K] in
/-- A line containing a `1` and any nonintegral palette value contains a
negative palette value. -/
theorem exists_negative_on_line_of_one_and_nonintegral
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (hplus : ∀ p, InCPlus (Nat.card K) (c p))
    (L : Grassmannian K V 2) (D : PointwiseLineCertificate K V c L)
    (p r : Point K V)
    (hpL : memSubspace K V p L.1) (hrL : memSubspace K V r L.1)
    (hp : c p = 1) (hr : ¬InZeroOne (c r)) :
    ∃ s : Point K V, memSubspace K V s L.1 ∧
      c s = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K := by
  have honePos := valueCount_pos_of_point K V c L 1 p hpL hp
  have hrPalette := hplus r
  rcases hrPalette with hneg | hzero | hinv | hone
  · exact exists_point_of_valueCount_pos K V c L _
      (valueCount_pos_of_point K V c L _ r hrL hneg)
  · exact (hr (Or.inl hzero)).elim
  · have hinvPos := valueCount_pos_of_point K V c L _ r hrL hinv
    have hclass := D.base.arithmetic.classification hK
    rw [D.oneCount_eq] at honePos
    rw [D.inverseCount_eq] at hinvPos
    have hnegPos : 0 < D.base.arithmetic.a := by
      rcases hclass with h | h | h | h | h | h
      <;> rcases h with ⟨ha, hb, hc, hd⟩
      <;> omega
    apply exists_point_of_valueCount_pos K V c L _
    rw [D.negativeCount_eq]
    exact hnegPos
  · exact (hr (Or.inr hone)).elim

omit [Finite K] in
/-- Two negative palette values on one line force a coefficient `1` on that
line (the last of the six patterns). -/
theorem exists_one_on_line_of_two_negative [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (L : Grassmannian K V 2) (D : PointwiseLineCertificate K V c L)
    (p r : Point K V) (hpr : p ≠ r)
    (hpL : memSubspace K V p L.1) (hrL : memSubspace K V r L.1)
    (hp : c p = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K)
    (hr : c r = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K) :
    ∃ s : Point K V, memSubspace K V s L.1 ∧ c s = 1 := by
  have htwo := two_le_valueCount_of_two_points K V c L _ p r hpr
    hpL hrL hp hr
  rw [D.negativeCount_eq] at htwo
  have hclass := D.base.arithmetic.classification hK
  have honePos : 0 < D.base.arithmetic.c := by
    rcases hclass with h | h | h | h | h | h
    <;> rcases h with ⟨ha, hb, hc, hd⟩
    <;> omega
  apply exists_point_of_valueCount_pos K V c L 1
  rw [D.oneCount_eq]
  exact honePos

omit [Finite K] in
/-- The complete global placement theorem in the proper-hyperplane case. -/
theorem hyperplane_locus_coefficient_classification
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (hV : 3 ≤ Module.finrank K V)
    (c : Point K V → ℚ)
    (hplus : ∀ p, InCPlus (Nat.card K) (c p))
    (D : PointwiseLineCertificateFamily K V c)
    (S : Submodule K V)
    (hcodim : Module.finrank K S + 1 = Module.finrank K V)
    (hS : ∀ p : Point K V,
      InZeroOne (c p) ↔ memSubspace K V p S)
    (hexternal : TwoExternalLinesThroughPointPrinciple K V) :
    ((∀ p, memSubspace K V p S → c p = 0) ∧
      ∀ p, ¬memSubspace K V p S → c p = 1 / Nat.card K) ∨
    ∃ p₀ : Point K V,
      ¬memSubspace K V p₀ S ∧
      c p₀ = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ∧
      (∀ p, memSubspace K V p S → c p = 0) ∧
      ∀ p, ¬memSubspace K V p S → p ≠ p₀ →
        c p = 1 / Nat.card K := by
  classical
  have hnegOne : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≠ 1 := by
    have hqpos : (0 : ℚ) < Nat.card K := by positivity
    have hnonneg : (0 : ℚ) ≤ (Nat.card K - 1 : ℕ) := by positivity
    have hle : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) hqpos.le
    linarith
  have hnoOne : ∀ p, c p ≠ 1 := by
    intro p hp
    have hpS : memSubspace K V p S := (hS p).mp (Or.inr hp)
    obtain ⟨L, M, hLM, hpL, hpM, ⟨r, hrL, hrS⟩, ⟨s, hsM, hsS⟩⟩ :=
      hexternal S p hV hcodim hpS
    have hrNon : ¬InZeroOne (c r) := fun h => hrS ((hS r).mp h)
    have hsNon : ¬InZeroOne (c s) := fun h => hsS ((hS s).mp h)
    obtain ⟨r', hr'L, hr'⟩ := exists_negative_on_line_of_one_and_nonintegral
      K V hK c hplus L (D.certificate L) p r hpL hrL hp hrNon
    obtain ⟨s', hs'M, hs'⟩ := exists_negative_on_line_of_one_and_nonintegral
      K V hK c hplus M (D.certificate M) p s hpM hsM hp hsNon
    have hpr' : p ≠ r' := by
      intro h
      apply hnegOne
      calc
        -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K = c r' := hr'.symm
        _ = c p := congrArg c h.symm
        _ = 1 := hp
    have hps' : p ≠ s' := by
      intro h
      apply hnegOne
      calc
        -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K = c s' := hs'.symm
        _ = c p := congrArg c h.symm
        _ = 1 := hp
    have hr's' : r' ≠ s' := by
      intro hrs
      subst s'
      have hLpair := pairLine_unique K V p r' hpr' L hpL hr'L
      have hMpair := pairLine_unique K V p r' hpr' M hpM hs'M
      exact hLM (hLpair.trans hMpair.symm)
    let N := pairLine K V r' s' hr's'
    obtain ⟨t, htN, ht⟩ := exists_one_on_line_of_two_negative
      K V hK c N (D.certificate N) r' s' hr's'
      (left_mem_pairLine K V r' s' hr's')
      (right_mem_pairLine K V r' s' hr's') hr' hs'
    have htp : t = p := atMostOne_one K V hK c D t p ht hp
    subst t
    have hNL := pairLine_unique K V p r' hpr' N htN
      (left_mem_pairLine K V r' s' hr's')
    have hLL := pairLine_unique K V p r' hpr' L hpL hr'L
    have hNM := pairLine_unique K V p s' hps' N htN
      (right_mem_pairLine K V r' s' hr's')
    have hMM := pairLine_unique K V p s' hps' M hpM hs'M
    exact hLM (hLL.trans hNL.symm |>.trans (hNM.trans hMM.symm))
  have hinZero : ∀ p, memSubspace K V p S → c p = 0 := by
    intro p hpS
    exact ((hS p).mpr hpS).resolve_right (hnoOne p)
  have hnegUnique : ∀ p r,
      c p = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K →
      c r = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K → p = r := by
    intro p r hp hr
    by_contra hpr
    let L := pairLine K V p r hpr
    obtain ⟨t, htL, ht⟩ := exists_one_on_line_of_two_negative
      K V hK c L (D.certificate L) p r hpr
      (left_mem_pairLine K V p r hpr)
      (right_mem_pairLine K V p r hpr) hp hr
    exact hnoOne t ht
  by_cases hneg : ∃ p,
      c p = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K
  · obtain ⟨p₀, hp₀⟩ := hneg
    right
    have hp₀S : ¬memSubspace K V p₀ S := by
      intro hmem
      have := hinZero p₀ hmem
      have hneq : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≠ 0 := by
        intro hz
        have hcast : ((Nat.card K - 1 : ℕ) : ℚ) = 0 := by
          have hq0 : (Nat.card K : ℚ) ≠ 0 := by positivity
          field_simp [hq0] at hz
          linarith
        have : Nat.card K - 1 = 0 := by exact_mod_cast hcast
        omega
      exact hneq (hp₀.symm.trans this)
    refine ⟨p₀, hp₀S, hp₀, hinZero, ?_⟩
    intro p hpS hpp₀
    rcases hplus p with hpneg | hpzero | hpinv | hpone
    · exact False.elim (hpp₀ (hnegUnique p p₀ hpneg hp₀))
    · exact False.elim (hpS ((hS p).mp (Or.inl hpzero)))
    · exact hpinv
    · exact False.elim (hnoOne p hpone)
  · left
    refine ⟨hinZero, ?_⟩
    intro p hpS
    rcases hplus p with hpneg | hpzero | hpinv | hpone
    · exact False.elim (hneg ⟨p, hpneg⟩)
    · exact False.elim (hpS ((hS p).mp (Or.inl hpzero)))
    · exact hpinv
    · exact False.elim (hnoOne p hpone)

omit [Finite K] in
/-- Unconditional form of the proper-hyperplane coefficient classification
in ambient dimension at least three. -/
theorem hyperplane_locus_coefficient_classification_unconditional
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (hV : 3 ≤ Module.finrank K V)
    (c : Point K V → ℚ)
    (hplus : ∀ p, InCPlus (Nat.card K) (c p))
    (D : PointwiseLineCertificateFamily K V c)
    (S : Submodule K V)
    (hcodim : Module.finrank K S + 1 = Module.finrank K V)
    (hS : ∀ p : Point K V,
      InZeroOne (c p) ↔ memSubspace K V p S) :
    ((∀ p, memSubspace K V p S → c p = 0) ∧
      ∀ p, ¬memSubspace K V p S → c p = 1 / Nat.card K) ∨
    ∃ p₀ : Point K V,
      ¬memSubspace K V p₀ S ∧
      c p₀ = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ∧
      (∀ p, memSubspace K V p S → c p = 0) ∧
      ∀ p, ¬memSubspace K V p S → p ≠ p₀ →
        c p = 1 / Nat.card K :=
  hyperplane_locus_coefficient_classification K V hK hV c hplus D S
    hcodim hS (twoExternalLinesThroughPointPrinciple K V)

end GlobalHyperplaneLinePatterns

end GrassmannDegreeOne.GeneralQ
