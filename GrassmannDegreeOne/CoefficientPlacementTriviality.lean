import GrassmannDegreeOne.GlobalHyperplaneLinePatterns
import GrassmannDegreeOne.HyperplaneCoordinateCount

/-!
# From classified point coefficients to trivial line functions

The exact coefficient placements from Step 2 are converted here into the
four positive-orientation trivial forms.  Complementation supplies the other
four forms.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace CoefficientPlacementTriviality

open CPlusZeroOneLocus
open GlobalHyperplaneLinePatterns
open PointwiseFourValueLinePatterns
open ReflectedFourValueLineMixing

/-- A line function represented by rational point coefficients. -/
def RationalCoefficientExpansion [Fintype (Point K V)]
    (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℚ) : Prop :=
  ∀ W, f W = ∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W

omit [Finite K] in
/-- Every codimension-one submodule is the kernel hyperplane of a projective
covector. -/
theorem exists_covector_kernel_eq [FiniteDimensional K V]
    (S : Submodule K V)
    (hcodim : Module.finrank K S + 1 = Module.finrank K V) :
    ∃ r : Covector K V, r.submodule.dualCoannihilator = S := by
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hdual : Module.finrank K S.dualAnnihilator = 1 := by omega
  let Phi : Grassmannian K (Module.Dual K V) 1 := ⟨S.dualAnnihilator, hdual⟩
  let r : Covector K V :=
    (Projectivization.equivSubmodule K (Module.Dual K V)).symm Phi
  refine ⟨r, ?_⟩
  have hr : r.submodule = S.dualAnnihilator := by
    change ((Projectivization.equivSubmodule K (Module.Dual K V)) r).1 = Phi.1
    rw [Equiv.apply_symm_apply]
  rw [hr]
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

omit [Field K] [Finite K] in
private theorem cast_inv_card :
    (((1 / (Nat.card K : ℚ)) : ℚ) : ℝ) =
      1 / (Nat.card K : ℝ) := by
  norm_num [div_eq_mul_inv]

/-- The uniform outside coefficient placement is the point-coordinate
expansion of the complemented hyperplane indicator. -/
theorem uniform_outside_expansion
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (r : Covector K V)
    (hc : (∀ p, Incident K V p r → c p = 0) ∧
      ∀ p, ¬Incident K V p r → c p = 1 / Nat.card K) :
    ∀ W : Grassmannian K V 2,
      (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        1 - hyperplaneIndicator K V r W := by
  classical
  intro W
  let counts := hyperplaneDesignCountLaw K V 2 (by omega)
  calc
    (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        (1 / (Nat.card K : ℝ)) *
          ∑ p : Point K V, pointOutsideHyperplaneTerm K V p r W := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hpr : Incident K V p r
      · rw [hc.1 p hpr]
        simp [pointOutsideHyperplaneTerm, hpr]
      · rw [hc.2 p hpr, cast_inv_card K]
        simp [pointOutsideHyperplaneTerm, hpr]
    _ = (1 / (Nat.card K : ℝ)) *
          ((Nat.card K : ℝ) * (1 - hyperplaneIndicator K V r W)) := by
      rw [counts.points_outside_hyperplane]
      have hcount : counts.outsideCount = (Nat.card K : ℝ) := by
        norm_num [counts, hyperplaneDesignCountLaw,
          hyperplaneDesignCountLaw_of_outsidePointCount, affineFiberNumber]
      rw [hcount]
    _ = 1 - hyperplaneIndicator K V r W := by
      have hq : (Nat.card K : ℝ) ≠ 0 := by positivity
      field_simp

/-- The placement with one exceptional negative coefficient subtracts the
corresponding point indicator from the uniform outside expansion. -/
theorem exceptional_outside_expansion
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (r : Covector K V) (p₀ : Point K V)
    (hp₀r : ¬Incident K V p₀ r)
    (hp₀ : c p₀ = -((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K)
    (hin : ∀ p, Incident K V p r → c p = 0)
    (hout : ∀ p, ¬Incident K V p r → p ≠ p₀ →
      c p = 1 / Nat.card K) :
    ∀ W : Grassmannian K V 2,
      (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        1 - pointIndicator K V p₀ W - hyperplaneIndicator K V r W := by
  classical
  intro W
  let base : Point K V → ℚ := fun p =>
    if Incident K V p r then 0 else 1 / Nat.card K
  have hbase : (∀ p, Incident K V p r → base p = 0) ∧
      ∀ p, ¬Incident K V p r → base p = 1 / Nat.card K := by
    constructor <;> intro p hp <;> simp [base, hp]
  have hc : ∀ p, (c p : ℝ) = (base p : ℝ) -
      (if p = p₀ then 1 else 0) := by
    intro p
    by_cases hp : p = p₀
    · subst p
      rw [hp₀]
      simp [base, hp₀r]
      have hq : (Nat.card K : ℚ) ≠ 0 := by positivity
      field_simp [hq]
    · by_cases hpr : Incident K V p r
      · rw [hin p hpr]
        simp [base, hpr, hp]
      · rw [hout p hpr hp]
        simp [base, hpr, hp]
  simp_rw [hc, sub_mul, Finset.sum_sub_distrib]
  rw [uniform_outside_expansion K V hK base r hbase W]
  have hpoint :
      (∑ p : Point K V,
        (if p = p₀ then (1 : ℝ) else 0) * pointIndicator K V p W) =
        pointIndicator K V p₀ W := by simp
  rw [hpoint]
  ring

/-- The positive-orientation pointwise classification evaluates to one of
`zero`, `point`, `hyperplaneComplement`, or
`pointHyperplaneComplement`. -/
theorem positive_pointwise_classification_isTrivial
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (hV : 3 ≤ Module.finrank K V)
    (f : Grassmannian K V 2 → ℝ)
    (c : Point K V → ℚ)
    (hexp : RationalCoefficientExpansion K V f c)
    (hplus : ∀ p, InCPlus (Nat.card K) (c p))
    (D : PointwiseLineCertificateFamily K V c) :
    IsTrivial K V f := by
  classical
  obtain ⟨S, hS, hcase⟩ :=
    PostFourValueComposition.exists_zeroOne_locus_top_or_hyperplane
      K V hK c D.toLineCertificateFamily
  rcases hcase with rfl | hcodim
  · have hall : ∀ p : Point K V, InZeroOne (c p) := by
      intro p
      exact (hS p).mpr le_top
    rcases top_locus_coefficient_classification K V hK c hall D with
      hzero | ⟨p₀, hp₀, hrest⟩
    · refine ⟨.zero, funext fun W => ?_⟩
      rw [hexp W]
      simp [hzero, TrivialForm.eval]
    · refine ⟨.point p₀, funext fun W => ?_⟩
      rw [hexp W]
      change (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        pointIndicator K V p₀ W
      calc
        (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
            ∑ p : Point K V,
              (if p = p₀ then (1 : ℝ) else 0) *
                pointIndicator K V p W := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p = p₀
          · subst p
            simp [hp₀]
          · simp [hp, hrest p hp]
        _ = pointIndicator K V p₀ W := by simp
  · rcases hyperplane_locus_coefficient_classification_unconditional
      K V hK hV c hplus D S hcodim hS with
      huniform | ⟨p₀, hp₀S, hp₀, hin, hout⟩
    · obtain ⟨r, hr⟩ := exists_covector_kernel_eq K V S hcodim
      refine ⟨.hyperplaneComplement r, funext fun W => ?_⟩
      rw [hexp W]
      change (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        1 - hyperplaneIndicator K V r W
      apply uniform_outside_expansion K V hK c r
      constructor
      · intro p hp
        exact huniform.1 p (by simpa [memSubspace, Incident, hr] using hp)
      · intro p hp
        exact huniform.2 p (by simpa [memSubspace, Incident, hr] using hp)
    · obtain ⟨r, hr⟩ := exists_covector_kernel_eq K V S hcodim
      have hp₀r : ¬Incident K V p₀ r := by
        simpa [memSubspace, Incident, hr] using hp₀S
      refine ⟨.pointHyperplaneComplement p₀ r hp₀r,
        funext fun W => ?_⟩
      rw [hexp W]
      change (∑ p : Point K V, (c p : ℝ) * pointIndicator K V p W) =
        1 - pointIndicator K V p₀ W - hyperplaneIndicator K V r W
      apply exceptional_outside_expansion K V hK c r p₀ hp₀r hp₀
      · intro p hp
        exact hin p (by simpa [memSubspace, Incident, hr] using hp)
      · intro p hp hpne
        exact hout p (by simpa [memSubspace, Incident, hr] using hp) hpne

/-- Reflecting rational coefficients gives the point expansion of the
Boolean complement.  The constant term works because every projective line
has `q+1` points. -/
theorem reflectedCoefficient_expansion
    [Fintype (Point K V)]
    (f : Grassmannian K V 2 → ℝ)
    (c : Point K V → ℚ)
    (hexp : RationalCoefficientExpansion K V f c) :
    RationalCoefficientExpansion K V
      (functionComplement K V f)
      (PostFourValueComposition.reflectedCoefficient K V c) := by
  classical
  intro W
  change 1 - f W =
    ∑ p : Point K V,
      (PostFourValueComposition.reflectedCoefficient K V c p : ℝ) *
        pointIndicator K V p W
  rw [hexp W]
  simp only [PostFourValueComposition.reflectedCoefficient]
  have hcast :
      (((1 / ((Nat.card K + 1 : ℕ) : ℚ)) : ℚ) : ℝ) =
        1 / ((Nat.card K + 1 : ℕ) : ℝ) := by
    norm_num [div_eq_mul_inv]
  simp_rw [Rat.cast_sub, hcast, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, sum_pointIndicator K V 2 W]
  have hq : (((Nat.card K + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpoints : (projectivePointNumber K 2 : ℝ) =
      (Nat.card K + 1 : ℕ) := by
    norm_num [projectivePointNumber]
  rw [hpoints]
  field_simp

/-- Full post-four-value composition for line functions.  Either the given
coefficient vector or its Boolean reflection is positively oriented; the
corresponding pointwise classification gives a trivial form, and in the
second case complementation returns a trivial form for `f`. -/
theorem oriented_pointwise_classification_isTrivial
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (hV : 3 ≤ Module.finrank K V)
    (f : Grassmannian K V 2 → ℝ)
    (c : Point K V → ℚ)
    (hexp : RationalCoefficientExpansion K V f c)
    (hdisjoint : ∀ x,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x))
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hline : Geometric.RationalLineSumsBoolean K V c)
    (Dplus : (∀ p, InCPlus (Nat.card K) (c p)) →
      PointwiseLineCertificateFamily K V c)
    (Dminus : (∀ p, InCMinus (Nat.card K) (c p)) →
      PointwiseLineCertificateFamily K V
        (PostFourValueComposition.reflectedCoefficient K V c)) :
    IsTrivial K V f := by
  rcases Geometric.all_coefficients_in_one_reflectedPalette_of_booleanLineSums
      K V (by omega) c hdisjoint hcover hline with hplus | hminus
  · exact positive_pointwise_classification_isTrivial K V hK hV f c hexp
      hplus (Dplus hplus)
  · have hreflected : IsTrivial K V (functionComplement K V f) :=
      positive_pointwise_classification_isTrivial K V hK hV
        (functionComplement K V f)
        (PostFourValueComposition.reflectedCoefficient K V c)
        (reflectedCoefficient_expansion K V f c hexp)
        (fun p => PostFourValueComposition.reflectedCoefficient_inCPlus
          K V (hminus p)) (Dminus hminus)
    have htwice := IsTrivial.complement K V hreflected
    obtain ⟨t, ht⟩ := htwice
    refine ⟨t, ?_⟩
    calc
      f = functionComplement K V (functionComplement K V f) := by
        funext W
        simp [functionComplement]
      _ = t.eval := ht

/-- All post-four-value data needed for one Boolean degree-one line
function. -/
structure OrientedPointwiseLineData [Fintype (Point K V)]
    (f : Grassmannian K V 2 → ℝ) where
  coefficient : Point K V → ℚ
  expansion : RationalCoefficientExpansion K V f coefficient
  paletteDisjoint : ∀ x,
    ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x)
  paletteCover : FourValueLineTypeBridge.CoefficientClassCover K V coefficient
    (InCPlus (Nat.card K)) (InCMinus (Nat.card K))
  lineBoolean : Geometric.RationalLineSumsBoolean K V coefficient
  positiveCertificates :
    (∀ p, InCPlus (Nat.card K) (coefficient p)) →
      PointwiseLineCertificateFamily K V coefficient
  reflectedCertificates :
    (∀ p, InCMinus (Nat.card K) (coefficient p)) →
      PointwiseLineCertificateFamily K V
        (PostFourValueComposition.reflectedCoefficient K V coefficient)

/-- A construction of the oriented pointwise data for every Boolean
degree-one line function is precisely enough to prove line-DOT. -/
theorem isDOT_two_of_orientedPointwiseLineData
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (hV : 3 ≤ Module.finrank K V)
    (hdata : ∀ f : Grassmannian K V 2 → ℝ,
      IsBoolean K V f → HasDegreeOne K V f →
        Nonempty (OrientedPointwiseLineData K V f)) :
    IsDOT K V 2 := by
  intro f hf hdegree
  obtain ⟨D⟩ := hdata f hf hdegree
  exact oriented_pointwise_classification_isTrivial K V hK hV f
    D.coefficient D.expansion D.paletteDisjoint D.paletteCover D.lineBoolean
    D.positiveCertificates D.reflectedCertificates

end CoefficientPlacementTriviality

end GrassmannDegreeOne.GeneralQ
