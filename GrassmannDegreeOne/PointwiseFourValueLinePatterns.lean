import GrassmannDegreeOne.PostFourValueComposition
import GrassmannDegreeOne.ProjectivePlaneDesign

/-!
# Pointwise four-value line certificates

`CPlusZeroOneLocus.LineCertificate` remembers only the combined number of
zero-or-one coefficients.  The final classification also needs to know which
of the four concrete values occur.  This file strengthens that certificate
minimally by identifying each arithmetic multiplicity with its actual value
filter on the line.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace PointwiseFourValueLinePatterns

open CPlusZeroOneLocus
open FourValueLineTypeBridge
open ReflectedFourValueLineMixing
open ProjectivePlaneGeometry

/-- Number of occurrences of one specified rational coefficient on a line. -/
noncomputable def valueCount [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) (x : ℚ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (ProjectiveLinePoint K V L)).filter
    (fun p => c p.1 = x)).card

/-- A line certificate retaining the positions of all four concrete values
through their actual multiplicities. -/
structure PointwiseLineCertificate [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) where
  base : LineCertificate K V c L
  negativeCount_eq :
    valueCount K V c L (-((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K) =
      base.arithmetic.a
  inverseCount_eq :
    valueCount K V c L (1 / (Nat.card K : ℚ)) = base.arithmetic.b
  oneCount_eq : valueCount K V c L 1 = base.arithmetic.c
  zeroCount_eq : valueCount K V c L 0 = base.arithmetic.d

structure PointwiseLineCertificateFamily [Fintype (Point K V)]
    (c : Point K V → ℚ) where
  certificate : ∀ L : Grassmannian K V 2,
    PointwiseLineCertificate K V c L

def PointwiseLineCertificateFamily.toLineCertificateFamily
    [Fintype (Point K V)] {c : Point K V → ℚ}
    (D : PointwiseLineCertificateFamily K V c) :
    LineCertificateFamily K V c where
  certificate L := (D.certificate L).base

omit [Finite K] in
/-- On a line all of whose coefficients are zero or one, the two
nonintegral multiplicities vanish. -/
theorem nonintegralCounts_eq_zero_of_line_zeroOne
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (L : Grassmannian K V 2)
    (hzeroOne : ∀ p : Point K V, memSubspace K V p L.1 →
      InZeroOne (c p))
    (D : PointwiseLineCertificate K V c L) :
    D.base.arithmetic.a = 0 ∧ D.base.arithmetic.b = 0 := by
  classical
  have hq0 : (Nat.card K : ℚ) ≠ 0 := by positivity
  have hnegZero : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≠ 0 := by
    intro h
    have hcast : ((Nat.card K - 1 : ℕ) : ℚ) = 0 := by
      field_simp [hq0] at h
      linarith
    have : Nat.card K - 1 = 0 := by exact_mod_cast hcast
    omega
  have hnegOne : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≠ 1 := by
    intro h
    have hqpos : (0 : ℚ) < Nat.card K := by positivity
    have hnonneg : (0 : ℚ) ≤ (Nat.card K - 1 : ℕ) := by positivity
    have : -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) hqpos.le
    linarith
  have hinvZero : (1 / (Nat.card K : ℚ)) ≠ 0 := one_div_ne_zero hq0
  have hinvOne : (1 / (Nat.card K : ℚ)) ≠ 1 := by
    intro h
    have hqeq : (Nat.card K : ℚ) = 1 := by
      field_simp [hq0] at h
      linarith
    have : Nat.card K = 1 := by exact_mod_cast hqeq
    omega
  have hnegative : valueCount K V c L
      (-((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K) = 0 := by
    rw [valueCount, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro p _ hp
    rcases hzeroOne p.1 p.2 with hp0 | hp1
    · exact hnegZero (hp.symm.trans hp0)
    · exact hnegOne (hp.symm.trans hp1)
  have hinverse : valueCount K V c L (1 / (Nat.card K : ℚ)) = 0 := by
    rw [valueCount, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro p _ hp
    rcases hzeroOne p.1 p.2 with hp0 | hp1
    · exact hinvZero (hp.symm.trans hp0)
    · exact hinvOne (hp.symm.trans hp1)
  constructor
  · rw [← D.negativeCount_eq]
    exact hnegative
  · rw [← D.inverseCount_eq]
    exact hinverse

omit [Finite K] in
/-- Every integral line pattern contains at most one coefficient equal to
one. -/
theorem oneCount_le_one_of_line_zeroOne
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (L : Grassmannian K V 2)
    (hzeroOne : ∀ p : Point K V, memSubspace K V p L.1 →
      InZeroOne (c p))
    (D : PointwiseLineCertificate K V c L) :
    valueCount K V c L 1 ≤ 1 := by
  obtain ⟨ha, hb⟩ :=
    nonintegralCounts_eq_zero_of_line_zeroOne K V hK c L hzeroOne D
  have hclass := D.base.arithmetic.classification hK
  rw [ha, hb] at hclass
  rcases hclass with h | h | h | h | h | h
  <;> rcases h with ⟨_, _, hc, _⟩
  <;> rw [D.oneCount_eq, hc]
  <;> omega

omit [Finite K] in
/-- If the zero-one locus is the whole projective space, at most one ambient
coefficient equals one. -/
theorem atMostOne_one_of_top_locus
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (hall : ∀ p : Point K V, InZeroOne (c p))
    (D : PointwiseLineCertificateFamily K V c) :
    ∀ p q : Point K V, c p = 1 → c q = 1 → p = q := by
  classical
  intro p q hp hq
  by_contra hpq
  let L : Grassmannian K V 2 := pairLine K V p q hpq
  have hlineZeroOne : ∀ r : Point K V, memSubspace K V r L.1 →
      InZeroOne (c r) := fun r _ => hall r
  have honeCount := oneCount_le_one_of_line_zeroOne K V hK c L
    hlineZeroOne (D.certificate L)
  let pL : ProjectiveLinePoint K V L :=
    ⟨p, left_mem_pairLine K V p q hpq⟩
  let qL : ProjectiveLinePoint K V L :=
    ⟨q, right_mem_pairLine K V p q hpq⟩
  have hpLqL : pL ≠ qL := by
    intro h
    exact hpq (congrArg Subtype.val h)
  let ones : Finset (ProjectiveLinePoint K V L) :=
    Finset.univ.filter (fun r => c r.1 = 1)
  have hpair : ({pL, qL} : Finset (ProjectiveLinePoint K V L)) ⊆ ones := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [pL] using hp
    · simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [qL] using hq
  have htwo : 2 ≤ ones.card := by
    have := Finset.card_le_card hpair
    simpa [hpLqL] using this
  have : ones.card = valueCount K V c L 1 := rfl
  omega

omit [Finite K] in
/-- Complete coefficient restriction in the top-locus case: the vector is
zero everywhere or is the delta coefficient vector of one projective point. -/
theorem top_locus_coefficient_classification
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (hall : ∀ p : Point K V, InZeroOne (c p))
    (D : PointwiseLineCertificateFamily K V c) :
    (∀ p : Point K V, c p = 0) ∨
      ∃ p : Point K V, c p = 1 ∧
        ∀ q : Point K V, q ≠ p → c q = 0 := by
  classical
  by_cases hzero : ∀ p : Point K V, c p = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨p, hp⟩ := hzero
    have hp1 : c p = 1 := (hall p).resolve_left hp
    refine ⟨p, hp1, ?_⟩
    intro q hqp
    exact (hall q).resolve_right fun hq1 =>
      hqp (atMostOne_one_of_top_locus K V hK c hall D q p hq1 hp1)

omit [Finite K] in
/-- In the hyperplane-locus case, points on the hyperplane have integral
coefficients and points outside it have one of the two nonintegral positive
palette values. -/
theorem hyperplane_locus_pointwise_restrictions
    (c : Point K V → ℚ)
    (hplus : ∀ p : Point K V, InCPlus (Nat.card K) (c p))
    (S : Submodule K V)
    (hS : ∀ p : Point K V,
      InZeroOne (c p) ↔ memSubspace K V p S) :
    (∀ p : Point K V, memSubspace K V p S → c p = 0 ∨ c p = 1) ∧
    (∀ p : Point K V, ¬memSubspace K V p S →
      c p = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K ∨
        c p = 1 / Nat.card K) := by
  constructor
  · intro p hp
    exact (hS p).mpr hp
  · intro p hp
    rcases hplus p with hneg | hzero | hinv | hone
    · exact Or.inl hneg
    · exact (hp ((hS p).mp (Or.inl hzero))).elim
    · exact Or.inr hinv
    · exact (hp ((hS p).mp (Or.inr hone))).elim

end PointwiseFourValueLinePatterns

end GrassmannDegreeOne.GeneralQ
