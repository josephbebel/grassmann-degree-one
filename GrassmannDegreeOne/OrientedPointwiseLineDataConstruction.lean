import GrassmannDegreeOne.CoefficientPlacementTriviality
import GrassmannDegreeOne.FiniteFourFiberPartition

/-!
# Construction of the final oriented pointwise line data

This file supplies the formal bridges from a rational point expansion and
palette cover to the final `OrientedPointwiseLineData` interface.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace OrientedPointwiseLineDataConstruction

open CoefficientPlacementTriviality
open PointwiseFourValueLinePatterns
open ReflectedFourValueLineMixing
open FiniteFourFiberPartition

omit [Field K] [Finite K] in
/-- The two reflected rational palettes are disjoint for `q ≥ 2`. -/
theorem cPlus_cMinus_disjoint (hK : 2 ≤ Nat.card K) :
    ∀ x : ℚ,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x) := by
  intro x hx
  rcases hx with ⟨hplus, y, hyplus, hxy⟩
  rcases hplus with rfl | rfl | rfl | rfl <;>
    rcases hyplus with rfl | rfl | rfl | rfl
  all_goals
    have hq : (Nat.card K : ℚ) ≠ 0 := by positivity
    have hq1 : ((Nat.card K + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : ((Nat.card K - 1 : ℕ) : ℚ) =
        (Nat.card K : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hKcast : (2 : ℚ) ≤ Nat.card K := by exact_mod_cast hK
    field_simp [hq, hq1] at hxy
    simp only [hsub, Nat.cast_add, Nat.cast_one, zero_mul, mul_zero,
      sub_zero] at hxy
    nlinarith

omit [Finite K] in
/-- Restricting the ambient point expansion to the incident points of one
line identifies it with the subtype sum used by the palette arithmetic. -/
theorem real_lineSum_eq_expansion [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) :
    (∑ p : ProjectiveLinePoint K V L, (c p.1 : ℝ)) =
      ∑ p : Point K V, (c p : ℝ) * pointIndicator K V p L := by
  classical
  calc
    (∑ p : ProjectiveLinePoint K V L, (c p.1 : ℝ)) =
        ∑ p ∈ (Finset.univ : Finset (Point K V)).filter
          (fun p => memSubspace K V p L.1), (c p : ℝ) := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ p : Point K V, (c p : ℝ) * pointIndicator K V p L := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : memSubspace K V p L.1 <;>
        simp [pointIndicator, hp]

omit [Finite K] in
/-- A Boolean real line function with a rational point expansion has Boolean
rational coefficient sums on every projective line. -/
theorem rationalLineSumsBoolean_of_expansion
    [Fintype (Point K V)]
    (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℚ)
    (hbool : IsBoolean K V f)
    (hexp : RationalCoefficientExpansion K V f c) :
    Geometric.RationalLineSumsBoolean K V c := by
  intro L
  have hreal : (∑ p : ProjectiveLinePoint K V L, (c p.1 : ℝ)) = f L := by
    rw [real_lineSum_eq_expansion K V c L, ← hexp L]
  rcases hbool L with hzero | hone
  · left
    apply_mod_cast hreal.trans hzero
  · right
    apply_mod_cast hreal.trans hone

/-- The four concrete positive-palette fibers and a Boolean line sum give
the complete pointwise certificate family. -/
noncomputable def pointwiseCertificates_of_CPlus
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (hplus : ∀ p, InCPlus (Nat.card K) (c p))
    (hline : Geometric.RationalLineSumsBoolean K V c) :
    PointwiseLineCertificateFamily K V c := by
  classical
  let q := Nat.card K
  have hq : 2 ≤ q := hK
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by omega)
  have hqcast : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let neg : ℚ := -((q - 1 : ℕ) : ℚ) / q
  let inv : ℚ := 1 / (q : ℚ)
  have hnegninv : neg ≠ inv := by
    dsimp [neg, inv]
    rw [hsub]
    field_simp [hq0]
    nlinarith
  have hnegn1 : neg ≠ 1 := by
    dsimp [neg]
    rw [hsub]
    field_simp [hq0]
    nlinarith
  have hnegn0 : neg ≠ 0 := by
    dsimp [neg]
    rw [hsub]
    field_simp [hq0]
    nlinarith
  have hinvn1 : inv ≠ 1 := by
    dsimp [inv]
    field_simp [hq0]
    exact_mod_cast (show 1 ≠ q by omega)
  have hinvn0 : inv ≠ 0 := one_div_ne_zero hq0
  refine ⟨fun L => ?_⟩
  let x : ProjectiveLinePoint K V L → ℚ := fun p => c p.1
  let FD : FourFiberData x neg inv 1 0 :=
    { ne₁₂ := hnegninv
      ne₁₃ := hnegn1
      ne₁₄ := hnegn0
      ne₂₃ := hinvn1
      ne₂₄ := hinvn0
      ne₃₄ := one_ne_zero
      exhaustive := fun p => by
        rcases hplus p.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)) }
  let a := fiberCount x neg
  let b := fiberCount x inv
  let cc := fiberCount x 1
  let d := fiberCount x 0
  have htotal : a + b + cc + d = q + 1 := by
    rw [card_partition FD]
    exact projectiveLinePoint_card K V L
  have hweighted := weighted_sum FD
  let lineSum := ∑ p : ProjectiveLinePoint K V L, c p.1
  let eps : ℕ := if lineSum = 0 then 0 else 1
  have heps : eps = 0 ∨ eps = 1 := by
    unfold eps
    split <;> simp
  have hsumE : lineSum = (eps : ℚ) := by
    by_cases hz : lineSum = 0
    · simp [eps, hz]
    · have ho : lineSum = 1 := (hline L).resolve_left hz
      simp [eps, ho]
  have hclearedQ : (b : ℚ) + q * cc =
      (q - 1 : ℕ) * a + q * eps := by
    change lineSum = (a : ℚ) * neg + (b : ℚ) * inv +
      (cc : ℚ) * 1 + (d : ℚ) * 0 at hweighted
    rw [hsumE] at hweighted
    dsimp [neg, inv] at hweighted
    rw [hsub] at hweighted ⊢
    field_simp [hq0] at hweighted ⊢
    linarith
  have hcleared : b + q * cc = (q - 1) * a + q * eps := by
    exact_mod_cast hclearedQ
  have hdiv : q ∣ a + b := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(a : ℤ) + eps - cc, ?_⟩
    have hclearedZ : (b : ℤ) + q * cc =
        ((q - 1 : ℕ) : ℤ) * a + q * eps := by
      exact_mod_cast hcleared
    push_cast at ⊢
    have hsubZ : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsubZ] at hclearedZ
    linear_combination hclearedZ
  have hnon : a + b = 0 ∨ a + b = q := by
    obtain ⟨m, hm⟩ := hdiv
    have hab : a + b ≤ q + 1 := by omega
    have hmle : m ≤ 1 := by nlinarith
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left; omega
    · right
      have : m = 1 := by omega
      subst m
      omega
  refine
    { base :=
        { arithmetic :=
            { a := a, b := b, c := cc, d := d, eps := eps
              total := htotal, booleanValue := heps
              clearedSum := hcleared, nonintegralCount := hnon }
          zeroOneCount_eq := ?_ }
      negativeCount_eq := rfl, inverseCount_eq := rfl,
      oneCount_eq := rfl, zeroCount_eq := rfl }
  have hzeroOne :
      CPlusZeroOneLocus.zeroOneCount K V c L =
        (Finset.univ.filter fun p : ProjectiveLinePoint K V L =>
          c p.1 = 0 ∨ c p.1 = 1).card := by
    unfold CPlusZeroOneLocus.zeroOneCount
    congr 1
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hfilter :
      (Finset.univ.filter fun p : ProjectiveLinePoint K V L =>
        c p.1 = 0 ∨ c p.1 = 1) =
      (Finset.univ.filter fun p : ProjectiveLinePoint K V L => x p = 1) ∪
      (Finset.univ.filter fun p : ProjectiveLinePoint K V L => x p = 0) := by
    ext p
    simp [x, or_comm]
  have hdisjoint : Disjoint
      (Finset.univ.filter fun p : ProjectiveLinePoint K V L => x p = 1)
      (Finset.univ.filter fun p : ProjectiveLinePoint K V L => x p = 0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp0
    rw [hp0] at hp1
    norm_num at hp1
  exact hzeroOne.trans ((congrArg Finset.card hfilter).trans
    (Finset.card_union_of_disjoint hdisjoint))

/-- Boolean line sums are preserved, with zero and one interchanged, by the
coefficient reflection belonging to Boolean complementation. -/
theorem rationalLineSumsBoolean_reflected
    [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hline : Geometric.RationalLineSumsBoolean K V c) :
    Geometric.RationalLineSumsBoolean K V
      (PostFourValueComposition.reflectedCoefficient K V c) := by
  classical
  intro L
  have hconst :
      (∑ _p : ProjectiveLinePoint K V L,
        (1 / ((Nat.card K + 1 : ℕ) : ℚ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, projectiveLinePoint_card K V L]
    have hne : ((Nat.card K : ℚ) + 1) ≠ 0 := by positivity
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  have hreflect :
      (∑ p : ProjectiveLinePoint K V L,
        PostFourValueComposition.reflectedCoefficient K V c p.1) =
      1 - ∑ p : ProjectiveLinePoint K V L, c p.1 := by
    simp_rw [PostFourValueComposition.reflectedCoefficient]
    rw [Finset.sum_sub_distrib, hconst]
  rcases hline L with hz | ho
  · right
    rw [hreflect, hz]
    norm_num
  · left
    rw [hreflect, ho]
    norm_num

/-- Once the local six-pattern certificate constructor is supplied, all
remaining fields of `OrientedPointwiseLineData` follow formally from the
rational expansion and palette cover. -/
noncomputable def orientedPointwiseLineData_of_rationalExpansion
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℚ)
    (hbool : IsBoolean K V f)
    (hexp : RationalCoefficientExpansion K V f c)
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K))) :
    OrientedPointwiseLineData K V f where
  coefficient := c
  expansion := hexp
  paletteDisjoint := cPlus_cMinus_disjoint K hK
  paletteCover := hcover
  lineBoolean := rationalLineSumsBoolean_of_expansion K V f c hbool hexp
  positiveCertificates := fun hplus =>
    pointwiseCertificates_of_CPlus K V hK c hplus
      (rationalLineSumsBoolean_of_expansion K V f c hbool hexp)
  reflectedCertificates := fun hminus =>
    pointwiseCertificates_of_CPlus K V hK
      (PostFourValueComposition.reflectedCoefficient K V c)
      (fun p => PostFourValueComposition.reflectedCoefficient_inCPlus
        K V (hminus p))
      (rationalLineSumsBoolean_reflected K V c
        (rationalLineSumsBoolean_of_expansion K V f c hbool hexp))

end OrientedPointwiseLineDataConstruction

end GrassmannDegreeOne.GeneralQ
