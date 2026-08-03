import GrassmannDegreeOne.BinaryCoefficientPropagation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Propagation of the binary `C₊`/`C₋` coefficient type

Once the plane argument has excluded type `D`, every ambient rational
coefficient lies in `C`.  This file carries out the remaining line-local
arithmetic and Grassmann-graph propagation.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

noncomputable local instance : Fintype Point4 := Fintype.ofFinite Point4

abbrev LineContainedPoint (L : Line4) :=
  {p : Point4 // GrassmannDegreeOne.memSubspace FanoField V4 p L.1}

/-- Every binary projective line has exactly three points. -/
theorem lineContainedPoint_card (L : Line4) :
    Fintype.card (LineContainedPoint L) = 3 := by
  letI := Fintype.ofFinite (Point FanoField L.1)
  have hlocal : Fintype.card (Point FanoField L.1) = 3 := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank_two FanoField L.1 L.2]
    norm_num [Nat.card_zmod]
  exact (Fintype.card_congr
    (GrassmannDegreeOne.Restriction.pointEquivContained L.1)).symm.trans hlocal

/-- A harmless choice of numbering of the three points on a line. -/
noncomputable def linePointEquivFin3 (L : Line4) :
    LineContainedPoint L ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (lineContainedPoint_card L)

/-- The eight rational values in `C`, encoded once for the finite line
certificate below. -/
private def cValue (i : Fin 8) : ℚ :=
  match i.val with
  | 0 => -(1 / 2)
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 1
  | 4 => -(2 / 3)
  | 5 => -(1 / 6)
  | 6 => 1 / 3
  | _ => 5 / 6

/-- Membership in `C` supplies one of the eight finite indices.  Keeping this
single eight-way conversion separate prevents the line proof from elaborating
the full `8³` symbolic case tree. -/
private theorem exists_cValue_of_inC (x : ℚ) (hx : InC x) :
    ∃ i : Fin 8, x = cValue i := by
  simp only [InC, InCPlus, InCMinus, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with (((h | h) | h) | h) | (((h | h) | h) | h)
  · exact ⟨0, by simpa [cValue] using h⟩
  · exact ⟨1, by simpa [cValue] using h⟩
  · exact ⟨2, by simpa [cValue] using h⟩
  · exact ⟨3, by simpa [cValue] using h⟩
  · exact ⟨4, by simpa [cValue] using h⟩
  · exact ⟨5, by simpa [cValue] using h⟩
  · exact ⟨6, by simpa [cValue] using h⟩
  · exact ⟨7, by simpa [cValue] using h⟩

/-- Executable `8³` certificate for the arithmetic on one projective line. -/
private theorem cTriple_uniform_certificate : ∀ i j k : Fin 8,
    (cValue i + cValue j + cValue k = 0 ∨
      cValue i + cValue j + cValue k = 1) →
    (InCPlus (cValue i) ∧ InCPlus (cValue j) ∧ InCPlus (cValue k)) ∨
      (InCMinus (cValue i) ∧ InCMinus (cValue j) ∧
        InCMinus (cValue k)) := by
  native_decide

/-- The finite arithmetic at one line: three `C` coefficients with Boolean
sum lie either all in `C₊` or all in `C₋`. -/
theorem cTriple_uniform (a b d : ℚ)
    (ha : InC a) (hb : InC b) (hd : InC d)
    (hsum : a + b + d = 0 ∨ a + b + d = 1) :
    (InCPlus a ∧ InCPlus b ∧ InCPlus d) ∨
      (InCMinus a ∧ InCMinus b ∧ InCMinus d) := by
  obtain ⟨i, rfl⟩ := exists_cValue_of_inC a ha
  obtain ⟨j, rfl⟩ := exists_cValue_of_inC b hb
  obtain ⟨k, rfl⟩ := exists_cValue_of_inC d hd
  exact cTriple_uniform_certificate i j k hsum

/-- The ambient line sum is Boolean. -/
def RationalLineSumsBoolean (c : Point4 → ℚ) : Prop :=
  ∀ L : Line4,
    (∑ p : LineContainedPoint L, c p.1) = 0 ∨
      (∑ p : LineContainedPoint L, c p.1) = 1

def LineAllCPlus (c : Point4 → ℚ) (L : Line4) : Prop :=
  ∀ p : LineContainedPoint L, InCPlus (c p.1)

def LineAllCMinus (c : Point4 → ℚ) (L : Line4) : Prop :=
  ∀ p : LineContainedPoint L, InCMinus (c p.1)

/-- The three-point arithmetic gives a uniform sign on each intrinsic line. -/
theorem line_cplus_or_cminus (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c)
    (L : Line4) : LineAllCPlus c L ∨ LineAllCMinus c L := by
  let e := linePointEquivFin3 L
  let a := c (e.symm 0).1
  let b := c (e.symm 1).1
  let d := c (e.symm 2).1
  have hsum : a + b + d = 0 ∨ a + b + d = 1 := by
    have h := hline L
    rw [← e.symm.sum_comp] at h
    simpa only [Fin.sum_univ_three] using h
  rcases cTriple_uniform a b d
      (hallC (e.symm 0).1) (hallC (e.symm 1).1)
      (hallC (e.symm 2).1) hsum with hplus | hminus
  · left
    intro p
    have hp := e.symm_apply_apply p
    have hi : e p = 0 ∨ e p = 1 ∨ e p = 2 := by
      have hlt := (e p).isLt
      omega
    rcases hi with hi | hi | hi
    · have hp0 : e.symm 0 = p := by simpa [hi] using hp
      simpa [a, hp0] using hplus.1
    · have hp1 : e.symm 1 = p := by simpa [hi] using hp
      simpa [b, hp1] using hplus.2.1
    · have hp2 : e.symm 2 = p := by simpa [hi] using hp
      simpa [d, hp2] using hplus.2.2
  · right
    intro p
    have hp := e.symm_apply_apply p
    have hi : e p = 0 ∨ e p = 1 ∨ e p = 2 := by
      have hlt := (e p).isLt
      omega
    rcases hi with hi | hi | hi
    · have hp0 : e.symm 0 = p := by simpa [hi] using hp
      simpa [a, hp0] using hminus.1
    · have hp1 : e.symm 1 = p := by simpa [hi] using hp
      simpa [b, hp1] using hminus.2.1
    · have hp2 : e.symm 2 = p := by simpa [hi] using hp
      simpa [d, hp2] using hminus.2.2

theorem not_inCPlus_and_inCMinus (x : ℚ) :
    ¬(InCPlus x ∧ InCMinus x) := by
  intro hx
  rcases hx with ⟨hplus, hminus⟩
  simp only [InCPlus, InCMinus, Bool.or_eq_true,
    beq_iff_eq] at hplus hminus
  rcases hplus with ((h | h) | h) | h <;>
    rcases hminus with ((h' | h') | h') | h' <;>
      norm_num at h h' <;> linarith

inductive LineCoefficientType where
  | plus
  | minus
  deriving DecidableEq

noncomputable def lineCoefficientType (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c)
    (L : Line4) : LineCoefficientType := by
  classical
  exact if LineAllCPlus c L then .plus else .minus

theorem lineCoefficientType_plus_iff (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c)
    (L : Line4) :
    lineCoefficientType c hallC hline L = .plus ↔ LineAllCPlus c L := by
  classical
  simp [lineCoefficientType]

theorem lineCoefficientType_minus_iff (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c)
    (L : Line4) :
    lineCoefficientType c hallC hline L = .minus ↔ LineAllCMinus c L := by
  classical
  by_cases hplus : LineAllCPlus c L
  · have hnotminus : ¬LineAllCMinus c L := by
      intro hminus
      let p := (linePointEquivFin3 L).symm 0
      exact not_inCPlus_and_inCMinus (c p.1) ⟨hplus p, hminus p⟩
    simp [lineCoefficientType, hplus, hnotminus]
  · have hminus : LineAllCMinus c L :=
      (line_cplus_or_cminus c hallC hline L).resolve_left hplus
    simp [lineCoefficientType, hplus, hminus]

/-- Adjacent projective lines share a projective point. -/
theorem adjacentLines_commonPoint {L L' : Line4}
    (hLL' : GrassmannGraph.Adjacent FanoField V4 L L') :
    ∃ p : Point4,
      GrassmannDegreeOne.memSubspace FanoField V4 p L.1 ∧
        GrassmannDegreeOne.memSubspace FanoField V4 p L'.1 := by
  have hinter : Module.finrank FanoField
      ((L.1 ⊓ L'.1 : Submodule FanoField V4)) = 1 := by
    have h := hLL'.2
    omega
  let W : Grassmannian FanoField V4 1 :=
    ⟨(L.1 ⊓ L'.1 : Submodule FanoField V4), hinter⟩
  obtain ⟨p, hp⟩ :=
    GrassmannGraph.everySubspaceHasPoint_of_pos FanoField V4 (by omega) W
  exact ⟨p, hp.trans inf_le_left, hp.trans inf_le_right⟩

/-- Intersecting (equivalently adjacent distinct) lines have the same sign. -/
theorem lineCoefficientType_eq_of_adjacent (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c)
    {L L' : Line4} (hLL' : GrassmannGraph.Adjacent FanoField V4 L L') :
    lineCoefficientType c hallC hline L =
      lineCoefficientType c hallC hline L' := by
  obtain ⟨p, hpL, hpL'⟩ := adjacentLines_commonPoint hLL'
  by_contra htype
  cases hL : lineCoefficientType c hallC hline L <;>
    cases hL' : lineCoefficientType c hallC hline L'
  · exact htype (hL.trans hL'.symm)
  · have hplus := (lineCoefficientType_plus_iff c hallC hline L).mp hL
    have hminus := (lineCoefficientType_minus_iff c hallC hline L').mp hL'
    exact not_inCPlus_and_inCMinus (c p)
      ⟨hplus ⟨p, hpL⟩, hminus ⟨p, hpL'⟩⟩
  · have hminus := (lineCoefficientType_minus_iff c hallC hline L).mp hL
    have hplus := (lineCoefficientType_plus_iff c hallC hline L').mp hL'
    exact not_inCPlus_and_inCMinus (c p)
      ⟨hplus ⟨p, hpL'⟩, hminus ⟨p, hpL⟩⟩
  · exact htype (hL.trans hL'.symm)

/-- Grassmann connectivity propagates the line type, and every projective
point lies on a line; therefore all ambient coefficients lie in one class. -/
theorem all_cplus_or_all_cminus (c : Point4 → ℚ)
    (hallC : ∀ p, InC (c p)) (hline : RationalLineSumsBoolean c) :
    (∀ p, InCPlus (c p)) ∨ ∀ p, InCMinus (c p) := by
  have hV : 2 ≤ Module.finrank FanoField V4 := by
    rw [Module.finrank_fin_fun FanoField]
    omega
  obtain ⟨U, hU⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional
      FanoField V4 2 hV
  let L₀ : Line4 := ⟨U, hU⟩
  have huniform : ∀ L : Line4,
      lineCoefficientType c hallC hline L =
        lineCoefficientType c hallC hline L₀ := by
    intro L
    exact GrassmannGraph.localInvariant_constant_finiteDimensional
      FanoField V4 hV (lineCoefficientType c hallC hline)
      (fun _ _ h => lineCoefficientType_eq_of_adjacent c hallC hline h) L L₀
  cases htype : lineCoefficientType c hallC hline L₀
  · left
    intro p
    obtain ⟨L, hpL, _⟩ :=
      GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension
        FanoField V4
        (GrassmannGraph.hasSubspaceExtension_finiteDimensional FanoField V4)
        (by omega) hV p p
    have hL : lineCoefficientType c hallC hline L = .plus :=
      (huniform L).trans htype
    exact (lineCoefficientType_plus_iff c hallC hline L).mp hL ⟨p, hpL⟩
  · right
    intro p
    obtain ⟨L, hpL, _⟩ :=
      GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension
        FanoField V4
        (GrassmannGraph.hasSubspaceExtension_finiteDimensional FanoField V4)
        (by omega) hV p p
    have hL : lineCoefficientType c hallC hline L = .minus :=
      (huniform L).trans htype
    exact (lineCoefficientType_minus_iff c hallC hline L).mp hL ⟨p, hpL⟩

/-! ## Bridge to the encoded `C₊` classification -/

/-- Boolean complementation of an intrinsic line function.  This definition
lives here so the coefficient bridge and the final DOT composition can share
it without an import cycle. -/
def binaryFunctionComplement (f : Line4 → ℝ) : Line4 → ℝ :=
  fun L ↦ 1 - f L

/-- Every ambient projective point lies in a projective plane. -/
theorem exists_plane_containing_point (p : Point4) :
    ∃ A : Plane4,
      GrassmannDegreeOne.memSubspace FanoField V4 p A.1 := by
  have hpdim : Module.finrank FanoField p.submodule ≤ 3 := by
    rw [p.finrank_submodule]
    omega
  have h3V : 3 ≤ Module.finrank FanoField V4 := by
    rw [Module.finrank_fin_fun FanoField]
    omega
  obtain ⟨A, hpA, hA⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional FanoField V4
      p.submodule 3 hpdim h3V
  exact ⟨⟨A, hA⟩, hpA⟩

noncomputable def pointPlane (p : Point4) : Plane4 :=
  Classical.choose (exists_plane_containing_point p)

theorem point_mem_pointPlane (p : Point4) :
    GrassmannDegreeOne.memSubspace FanoField V4 p (pointPlane p).1 :=
  Classical.choose_spec (exists_plane_containing_point p)

/-- Choose the rational coefficient supplied on one plane containing `p`. -/
noncomputable def ambientRationalCoefficient
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) (p : Point4) : ℚ :=
  (ambientPlaneCoefficientData hbool hexp (pointPlane p)).coefficient
    ⟨p, point_mem_pointPlane p⟩

theorem ambientRationalCoefficient_cast_eq
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) (p : Point4) :
    (ambientRationalCoefficient hbool hexp p : ℝ) = c p :=
  ambientPlaneCoefficientData_cast_eq hbool hexp (pointPlane p)
    ⟨p, point_mem_pointPlane p⟩

theorem ambientRationalCoefficient_inC
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c)
    (hallC : ∀ A : Plane4,
      (ambientPlaneCoefficientData hbool hexp A).coefficientType = .C) :
    ∀ p, InC (ambientRationalCoefficient hbool hexp p) := by
  intro p
  have hlocal :=
    (ambientPlaneCoefficientData hbool hexp (pointPlane p)).coefficientType_eq_C_iff.mp
      (hallC (pointPlane p))
  exact hlocal ⟨p, point_mem_pointPlane p⟩

/-- The chosen rational coefficients still expand the original function. -/
theorem ambientRationalCoefficient_expansion
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) :
    EncodedCoefficientExpansion standardPG4Chart f
      (fun q ↦ ambientRationalCoefficient hbool hexp
        (standardPG4Chart.pointEquiv.symm q)) := by
  classical
  intro L
  rw [hexp L]
  calc
    (∑ p : Point4,
        if GrassmannDegreeOne.memSubspace FanoField V4 p L.1 then c p else 0) =
        ∑ p : Point4,
          if standardPG4Chart.pointEquiv p ∈
              (standardPG4Chart.lineEquiv L).points then
            (ambientRationalCoefficient hbool hexp p : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      have hmem := standardPG4Chart.point_mem_line p L
      by_cases hp : GrassmannDegreeOne.memSubspace FanoField V4 p L.1
      · have hp' : standardPG4Chart.pointEquiv p ∈
            (standardPG4Chart.lineEquiv L).points := hmem.mp hp
        simp [hp, hp', ambientRationalCoefficient_cast_eq hbool hexp p]
      · have hp' : standardPG4Chart.pointEquiv p ∉
            (standardPG4Chart.lineEquiv L).points :=
          fun h => hp (hmem.mpr h)
        simp [hp, hp']
    _ = ∑ q : PG4Index,
          if q ∈ (standardPG4Chart.lineEquiv L).points then
            (ambientRationalCoefficient hbool hexp
              (standardPG4Chart.pointEquiv.symm q) : ℝ) else 0 := by
      simpa using standardPG4Chart.pointEquiv.sum_comp
        (fun q => if q ∈ (standardPG4Chart.lineEquiv L).points then
          (ambientRationalCoefficient hbool hexp
            (standardPG4Chart.pointEquiv.symm q) : ℝ) else 0)
    _ = ∑ q ∈ (standardPG4Chart.lineEquiv L).points,
          (ambientRationalCoefficient hbool hexp
            (standardPG4Chart.pointEquiv.symm q) : ℝ) := by
      simp

/-- Booleanity of `f` turns the rational expansion into Boolean rational sums
on intrinsic lines. -/
theorem ambientRationalCoefficient_lineSumsBoolean
    {f : Line4 → ℝ} {c : Point4 → ℝ}
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c) :
    RationalLineSumsBoolean (ambientRationalCoefficient hbool hexp) := by
  classical
  intro L
  have hreal :
      (∑ p : LineContainedPoint L,
        (ambientRationalCoefficient hbool hexp p.1 : ℝ)) = f L := by
    calc
      (∑ p : LineContainedPoint L,
          (ambientRationalCoefficient hbool hexp p.1 : ℝ)) =
          ∑ p : LineContainedPoint L, c p.1 := by
        apply Finset.sum_congr rfl
        intro p _
        exact ambientRationalCoefficient_cast_eq hbool hexp p.1
      _ = f L := by
        rw [hexp L, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p _
          simp [p.2]
        · intro p₁ _ p₂ _ hp
          exact Subtype.ext hp
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
        · intro p _
          rfl
  rcases hbool L with hzero | hone
  · left
    apply Rat.cast_injective (α := ℝ)
    simpa using hreal.trans hzero
  · right
    apply Rat.cast_injective (α := ℝ)
    simpa using hreal.trans hone

/-- An encoded rational expansion of a Boolean function automatically has
the line-sum field required by `CPlusCoefficientData`. -/
theorem encodedExpansion_lineBoolean
    (f : Line4 → ℝ) (d : PG4Index → ℚ)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : EncodedCoefficientExpansion standardPG4Chart f d) :
    ∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, d p) = 0 ∨
        (∑ p ∈ pg4LinePoints r s, d p) = 1 := by
  classical
  intro r s hrs
  let E : EncodedLine := ⟨(r, s), hrs⟩
  let C := canonicalizeEncodedLine E
  let L := standardPG4Chart.lineEquiv.symm C
  have hpoints : C.points = pg4LinePoints r s := by
    exact canonicalizeEncodedLine_points E
  have hreal : (∑ p ∈ pg4LinePoints r s, (d p : ℝ)) = f L := by
    rw [hexp L, standardPG4Chart.lineEquiv.apply_symm_apply, hpoints]
  rcases hbool L with hzero | hone
  · left
    apply Rat.cast_injective (α := ℝ)
    simpa using hreal.trans hzero
  · right
    apply Rat.cast_injective (α := ℝ)
    simpa using hreal.trans hone

theorem cminus_to_cplus (x : ℚ) (hx : InCMinus x) :
    InCPlus (1 / 3 - x) := by
  simp only [InCMinus, InCPlus, Bool.or_eq_true, beq_iff_eq] at hx ⊢
  rcases hx with ((hx | hx) | hx) | hx
  · right; linarith
  · left; right; linarith
  · left; left; right; linarith
  · left; left; left; linarith

/-- Complementing a binary line function transforms coefficients by
`d_p = 1/3 - c_p`, since every projective line contains three points. -/
theorem complement_encodedExpansion (f : Line4 → ℝ) (d : PG4Index → ℚ)
    (hexp : EncodedCoefficientExpansion standardPG4Chart f d) :
    EncodedCoefficientExpansion standardPG4Chart
      (binaryFunctionComplement f) (fun p ↦ 1 / 3 - d p) := by
  classical
  intro L
  rw [binaryFunctionComplement, hexp L]
  simp_rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [Finset.sum_sub_distrib, Finset.sum_const, CanonicalEncodedLine.card]
  norm_num

/-- The coefficient-normalization bridge consumed by the final DOT
composition. -/
def UniformCToCPlusOrComplementData : Prop :=
  ∀ (f : Line4 → ℝ) (c : Point4 → ℝ)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hexp : IsGlobalCoefficientExpansion f c),
    (∀ A : Plane4,
      (ambientPlaneCoefficientData hbool hexp A).coefficientType = .C) →
      Nonempty (CPlusCoefficientData standardPG4Chart f) ∨
        Nonempty (CPlusCoefficientData standardPG4Chart
          (binaryFunctionComplement f))

theorem uniformCToCPlusOrComplementData :
    UniformCToCPlusOrComplementData := by
  intro f c hbool hexp hallC
  let d : Point4 → ℚ := ambientRationalCoefficient hbool hexp
  let e : PG4Index → ℚ := fun q => d (standardPG4Chart.pointEquiv.symm q)
  have hdC : ∀ p, InC (d p) :=
    ambientRationalCoefficient_inC hbool hexp hallC
  have hdline : RationalLineSumsBoolean d :=
    ambientRationalCoefficient_lineSumsBoolean hbool hexp
  have heexp : EncodedCoefficientExpansion standardPG4Chart f e :=
    ambientRationalCoefficient_expansion hbool hexp
  rcases all_cplus_or_all_cminus d hdC hdline with hplus | hminus
  · left
    refine ⟨{
      coefficient := e
      inCPlus := fun q => hplus (standardPG4Chart.pointEquiv.symm q)
      lineBoolean := encodedExpansion_lineBoolean f e hbool heexp
      expansion := heexp }⟩
  · right
    let e' : PG4Index → ℚ := fun q => 1 / 3 - e q
    have he'exp : EncodedCoefficientExpansion standardPG4Chart
        (binaryFunctionComplement f) e' :=
      complement_encodedExpansion f e heexp
    have hbool' : ∀ L, binaryFunctionComplement f L = 0 ∨
        binaryFunctionComplement f L = 1 := by
      intro L
      rcases hbool L with hzero | hone
      · right; simp [binaryFunctionComplement, hzero]
      · left; simp [binaryFunctionComplement, hone]
    refine ⟨{
      coefficient := e'
      inCPlus := fun q => cminus_to_cplus (e q)
        (hminus (standardPG4Chart.pointEquiv.symm q))
      lineBoolean := encodedExpansion_lineBoolean
        (binaryFunctionComplement f) e' hbool' he'exp
      expansion := he'exp }⟩

end GrassmannDegreeOne.Binary
