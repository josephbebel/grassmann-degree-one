import GrassmannDegreeOne.CoefficientPolarityNormalization
import GrassmannDegreeOne.OrientedPointwiseLineDataConstruction
import GrassmannDegreeOne.MainReduction

/-!
# Eventual line-DOT from the affine-Ramsey four-value theorem
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]

namespace EventualLineDOT

open CoefficientPlacementTriviality
open OrientedPointwiseLineDataConstruction
open ReflectedFourValueLineMixing

omit [Field K] [Finite K] in
/-- Every member of the real four-value palette has a rational representative
in the positive rational palette. -/
theorem exists_rational_CPlus_of_realFourValues
    (hK : 2 ≤ Nat.card K) {x : ℝ} (hx : InRealFourValues K x) :
    ∃ y : ℚ, (y : ℝ) = x ∧ InCPlus (Nat.card K) y := by
  have hsubQ : (((Nat.card K - 1 : ℕ) : ℚ) : ℝ) =
      (Nat.card K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    norm_num
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩
  · refine ⟨-((Nat.card K - 1 : ℕ) : ℚ) / Nat.card K, ?_, Or.inl rfl⟩
    norm_num [hsubQ, div_eq_mul_inv]
  · refine ⟨1 / Nat.card K, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    norm_num [div_eq_mul_inv]

/-- Choose rational representatives of a real four-value coefficient
function. -/
noncomputable def rationalizeFourValues
    {V : Type*} [AddCommGroup V] [Module K V]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℝ)
    (hfour : ∀ p, InRealFourValues K (c p)) : Point K V → ℚ :=
  fun p => Classical.choose
    (exists_rational_CPlus_of_realFourValues K hK (hfour p))

omit [Finite K] in
theorem rationalizeFourValues_cast
    {V : Type*} [AddCommGroup V] [Module K V]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℝ)
    (hfour : ∀ p, InRealFourValues K (c p)) (p : Point K V) :
    (rationalizeFourValues K hK c hfour p : ℝ) = c p :=
  (Classical.choose_spec
    (exists_rational_CPlus_of_realFourValues K hK (hfour p))).1

omit [Finite K] in
theorem rationalizeFourValues_inCPlus
    {V : Type*} [AddCommGroup V] [Module K V]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℝ)
    (hfour : ∀ p, InRealFourValues K (c p)) (p : Point K V) :
    InCPlus (Nat.card K) (rationalizeFourValues K hK c hfour p) :=
  (Classical.choose_spec
    (exists_rational_CPlus_of_realFourValues K hK (hfour p))).2

omit [Finite K] in
/-- Rationalization preserves a real point-coefficient expansion and gives
the positive half of the palette cover. -/
theorem rationalized_expansion_and_cover
    {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K)
    (f : Grassmannian K V 2 → ℝ) (c : Point K V → ℝ)
    (hexp : IsCoefficientExpansion K V f c)
    (hfour : ∀ p, InRealFourValues K (c p)) :
    RationalCoefficientExpansion K V f
        (rationalizeFourValues K hK c hfour) ∧
      FourValueLineTypeBridge.CoefficientClassCover K V
        (rationalizeFourValues K hK c hfour)
        (InCPlus (Nat.card K)) (InCMinus (Nat.card K)) := by
  classical
  constructor
  · intro L
    rw [hexp L]
    apply Finset.sum_congr rfl
    intro p _
    rw [rationalizeFourValues_cast K hK c hfour p]
  · intro p
    exact Or.inl (rationalizeFourValues_inCPlus K hK c hfour p)

/-- The affine-Ramsey four-value dimension is already a concrete coordinate
dimension at which line-DOT holds. -/
theorem exists_coordinate_lineDOT (hK : 2 ≤ Nat.card K) :
    ∃ N : ℕ, 4 ≤ N ∧ GrassmannDegreeOne.CoordinateDOT K N 2 := by
  classical
  obtain ⟨N, hN3, hN⟩ := exists_eventualOrientedGlobalFourValues K
  letI : Fintype (Point K (Fin N → K)) :=
    fintypePointOfFinite K (Fin N → K)
  have hfinrank : 3 ≤ Module.finrank K (Fin N → K) := by
    rw [Module.finrank_fin_fun K]
    omega
  refine ⟨N, hN3, ?_⟩
  intro f hbool hdegree
  obtain ⟨c, hexp⟩ := hdegree
  rcases hN f c hbool hexp with hfour | hfour
  · obtain ⟨hrat, hcover⟩ :=
      rationalized_expansion_and_cover K hK f c hexp hfour
    let D := orientedPointwiseLineData_of_rationalExpansion K (Fin N → K)
      hK f (rationalizeFourValues K hK c hfour) hbool hrat hcover
    exact oriented_pointwise_classification_isTrivial K (Fin N → K)
      hK hfinrank f D.coefficient D.expansion D.paletteDisjoint D.paletteCover
      D.lineBoolean D.positiveCertificates D.reflectedCertificates
  · have hbool' := hbool.complement
    have hexp' := reflectedRealCoefficient_expansion K hexp
    obtain ⟨hrat, hcover⟩ := rationalized_expansion_and_cover K hK
      (functionComplement K (Fin N → K) f) (reflectedRealCoefficient K c)
      hexp' hfour
    let D := orientedPointwiseLineData_of_rationalExpansion K (Fin N → K)
      hK (functionComplement K (Fin N → K) f)
      (rationalizeFourValues K hK (reflectedRealCoefficient K c) hfour)
      hbool' hrat hcover
    have htriv := oriented_pointwise_classification_isTrivial
      K (Fin N → K) hK hfinrank (functionComplement K (Fin N → K) f)
      D.coefficient D.expansion D.paletteDisjoint D.paletteCover
      D.lineBoolean D.positiveCertificates D.reflectedCertificates
    have := htriv.complement
    obtain ⟨t, ht⟩ := this
    refine ⟨t, ?_⟩
    calc
      f = functionComplement K (Fin N → K)
          (functionComplement K (Fin N → K) f) := by
        funext W
        simp [functionComplement]
      _ = t.eval := ht

end EventualLineDOT

end GrassmannDegreeOne.GeneralQ

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- The concrete affine-Ramsey line base, propagated upward by restriction,
is exactly the `EventuallyLineDOT` hypothesis consumed by `MainReduction`. -/
theorem eventuallyLineDOT_of_coordinateRestrictionStep3
    (hK : 2 ≤ Nat.card K) (hstep3 : CoordinateRestrictionStep3 K) :
    EventuallyLineDOT K := by
  obtain ⟨N, hN4, hbase⟩ :=
    GeneralQ.EventualLineDOT.exists_coordinate_lineDOT K hK
  let A := N - 2
  have hA : 2 ≤ A := by omega
  have hNA : A + 2 = N := by
    dsimp [A]
    omega
  refine ⟨A, hA, ?_⟩
  intro a ha
  apply hstep3 (a := A) (b := 2) (a' := a) hA (by omega) ha
  simpa [hNA] using hbase

end GrassmannDegreeOne
