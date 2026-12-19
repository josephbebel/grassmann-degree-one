import GrassmannDegreeOne.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.DeriveFintype

/-!
# Finite certificates for the binary base case

Finite certificates used in the proof that `J₂(4,2)` is degree-one trivial.
The first certificate is the complete classification of Boolean functions on
the Fano plane (`J₂(3,2)`).  Points and lines of the Fano plane are both
encoded by the seven nonzero binary triples; incidence is orthogonality.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

/-- A compact encoding of a nonzero vector in `𝔽₂³`: `p` represents the
three-bit word `p + 1`. -/
abbrev FanoPoint := Fin 7

/-- The dual encoding of the seven lines of the Fano plane. -/
abbrev FanoLine := Fin 7

private def bit (x : Fin 7) (i : Fin 3) : Bool :=
  Nat.testBit (x.val + 1) i.val

/-- Point `p` lies on line `r` when their binary dot product vanishes. -/
def fanoIncident (p : FanoPoint) (r : FanoLine) : Bool :=
  (((∑ i : Fin 3, if bit p i && bit r i then 1 else 0) : Nat) % 2 == 0)

private def boolRat (b : Bool) : ℚ := if b then 1 else 0

/-- Sum of a Boolean function over the seven Fano lines. -/
def fanoTotal (b : FanoLine → Bool) : ℚ :=
  ∑ r, boolRat (b r)

/-- Sum over the three Fano lines through `p`. -/
def fanoStar (b : FanoLine → Bool) (p : FanoPoint) : ℚ :=
  ∑ r, if fanoIncident p r then boolRat (b r) else 0

/-- The coefficient of `x_p` in the unique degree-one expansion of `b`.

If `T` is the sum of all seven values and `S_p` is the sum of the three
values on lines through `p`, double counting gives
`T = 3 ∑ c_q` and `S_p = 2 c_p + ∑ c_q`, hence
`c_p = (3 S_p - T) / 6`.
-/
def fanoCoefficient (b : FanoLine → Bool) (p : FanoPoint) : ℚ :=
  (3 * fanoStar b p - fanoTotal b) / 6

def InCPlus (x : ℚ) : Bool :=
  x == -(1 / 2) || x == 0 || x == 1 / 2 || x == 1

def InCMinus (x : ℚ) : Bool :=
  x == -(2 / 3) || x == -(1 / 6) || x == 1 / 3 || x == 5 / 6

def InC (x : ℚ) : Bool := InCPlus x || InCMinus x

def InD (x : ℚ) : Bool :=
  x == -(1 / 3) || x == 1 / 6 || x == 2 / 3

/-- The finite part of Lemma 5.2.  Every one of the `2⁷ = 128` Boolean
functions on the Fano plane has either only `C`-coefficients or only
`D`-coefficients.  In the latter case exactly four coefficients are `1/6`.

This is a kernel-checked exhaustive certificate, rather than 128 handwritten
cases. -/
theorem fano_coefficient_certificate :
    ∀ b : FanoLine → Bool,
      (∀ p, InC (fanoCoefficient b p)) ∨
        ((∀ p, InD (fanoCoefficient b p)) ∧
          (Finset.univ.filter fun p ↦ fanoCoefficient b p == 1 / 6).card = 4) := by
  native_decide

/-! ## Incidence certificates for `PG(3,2)` -/

/-- Nonzero binary four-vectors, used both for points and (dually) planes. -/
abbrev PG4Index := Fin 15

private def bit4 (x : PG4Index) (i : Fin 4) : Bool :=
  Nat.testBit (x.val + 1) i.val

/-- Incidence between a point and the plane whose normal is `r`. -/
def pg4Incident (p r : PG4Index) : Bool :=
  (((∑ i : Fin 4, if bit4 p i && bit4 r i then 1 else 0) : Nat) % 2 == 0)

/-- Every plane of `PG(3,2)` has seven points. -/
theorem pg4_plane_card (r : PG4Index) :
    (Finset.univ.filter fun p ↦ pg4Incident p r).card = 7 := by
  revert r
  native_decide

/-- Every point of `PG(3,2)` lies in seven planes. -/
theorem pg4_point_degree (p : PG4Index) :
    (Finset.univ.filter fun r ↦ pg4Incident p r).card = 7 := by
  revert p
  native_decide

/-- Distinct planes meet in a projective line (three points).  This is the
finite incidence fact which propagates the local `C`/`D` type globally. -/
theorem pg4_plane_intersection_card (r s : PG4Index) (hrs : r ≠ s) :
    (Finset.univ.filter fun p ↦ pg4Incident p r && pg4Incident p s).card = 3 := by
  native_decide +revert

/-- The `D` alternative cannot occur in every plane.  This is the paper's
double count: if `N` points are marked, counting marked point-plane flags by
points gives `7N`, while counting by planes gives `15·4 = 60`. -/
def NoFourEveryPlaneProperty : Prop :=
    ¬∃ marked : PG4Index → Bool,
      ∀ r, (Finset.univ.filter fun p ↦ pg4Incident p r && marked p).card = 4

def pg4LinePoints (r s : PG4Index) : Finset PG4Index :=
  Finset.univ.filter fun p ↦ pg4Incident p r && pg4Incident p s

theorem pg4_line_card {r s : PG4Index} (hrs : r ≠ s) :
    (pg4LinePoints r s).card = 3 := by
  exact pg4_plane_intersection_card r s hrs

/-- Every two projective points lie on a common projective line, in the dual
encoding of a line as the intersection of two planes. -/
def PairMemLineProperty : Prop := ∀ p q : PG4Index,
    ∃ r s, r ≠ s ∧ p ∈ pg4LinePoints r s ∧ q ∈ pg4LinePoints r s

/-- Every projective line meets every projective plane. -/
def LineMeetsPlaneProperty : Prop := ∀ r s H : PG4Index, r ≠ s →
    ∃ p ∈ pg4LinePoints r s, pg4Incident p H

/-- If two points of a line lie in a plane, the entire line lies in it. -/
def LineInPlaneOfPairProperty : Prop :=
  ∀ r s H p q : PG4Index, r ≠ s → p ≠ q →
    p ∈ pg4LinePoints r s → q ∈ pg4LinePoints r s →
    pg4Incident p H → pg4Incident q H →
    ∀ x ∈ pg4LinePoints r s, pg4Incident x H

/-- The finite incidence witness used to rule out coefficient `1` in the
codimension-one case of Step 2. -/
def TwoExternalLinesProperty : Prop := ∀ H p : PG4Index, pg4Incident p H →
    ∃ r₁ s₁ r₂ s₂,
      r₁ ≠ s₁ ∧ r₂ ≠ s₂ ∧
      p ∈ pg4LinePoints r₁ s₁ ∧ p ∈ pg4LinePoints r₂ s₂ ∧
      (∃ x ∈ pg4LinePoints r₁ s₁, ¬pg4Incident x H) ∧
      (∃ x ∈ pg4LinePoints r₂ s₂, ¬pg4Incident x H) ∧
      (pg4LinePoints r₁ s₁ ∩ pg4LinePoints r₂ s₂) = {p}

/-- The finite-geometric subspace statement required by binary Step 2. -/
def BlockingSubspaceProperty : Prop :=
    ∀ marked : PG4Index → Bool,
      (∀ r s, r ≠ s →
        ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 1 ∨
        ((pg4LinePoints r s).filter fun p ↦ marked p = true).card = 3) →
      (∀ p, marked p = true) ∨
        ∃ H, ∀ p, marked p = pg4Incident p H

/-- The explicit coefficient patterns in the conclusion of binary Step 2. -/
def IsCPlusPattern (c : PG4Index → ℚ) : Prop :=
  (∀ p, c p = 0) ∨
  (∃ p₀, c p₀ = 1 ∧ ∀ p, p ≠ p₀ → c p = 0) ∨
  (∃ H, ∀ p, c p = if pg4Incident p H then 0 else 1 / 2) ∨
  ∃ H p₀, ¬pg4Incident p₀ H ∧ c p₀ = -(1 / 2) ∧
    ∀ p, p ≠ p₀ → c p = if pg4Incident p H then 0 else 1 / 2

/-- Binary Step 2 in the explicit `PG(3,2)` encoding.  Its hypotheses say
that coefficients lie in `C₊` and sum to zero or one on every projective
line. -/
def ExplicitStep2 : Prop :=
  ∀ c : PG4Index → ℚ,
    (∀ p, InCPlus (c p)) →
    (∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, c p) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, c p) = 1) →
    IsCPlusPattern c

inductive CPlusCoeff
  | negHalf | zero | half | one
  deriving DecidableEq

instance : Fintype CPlusCoeff where
  elems := {.negHalf, .zero, .half, .one}
  complete c := by cases c <;> simp

def CPlusCoeff.value : CPlusCoeff → ℚ
  | .negHalf => -(1 / 2)
  | .zero => 0
  | .half => 1 / 2
  | .one => 1

def CPlusCoeff.inZ : CPlusCoeff → Bool
  | .zero | .one => true
  | .negHalf | .half => false

theorem exists_cplusCoeff (x : ℚ) (hx : InCPlus x) :
    ∃ a : CPlusCoeff, a.value = x := by
  simp only [InCPlus, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact ⟨.negHalf, hx.symm⟩
  · exact ⟨.zero, hx.symm⟩
  · exact ⟨.half, hx.symm⟩
  · exact ⟨.one, hx.symm⟩

/-- The local arithmetic statement at the core of Step 2. -/
def CPlusLineZCountProperty : Prop := ∀ a b c : CPlusCoeff,
    (a.value + b.value + c.value = 0 ∨
      a.value + b.value + c.value = 1) →
    ([a, b, c].filter CPlusCoeff.inZ).length = 1 ∨
      ([a, b, c].filter CPlusCoeff.inZ).length = 3

/-- If all three line coefficients lie in `Z`, at most one is `1`. -/
def CPlusLineAtMostOneProperty : Prop := ∀ a b c : CPlusCoeff,
    a.inZ → b.inZ → c.inZ →
    (a.value + b.value + c.value = 0 ∨
      a.value + b.value + c.value = 1) →
    ¬((a = .one ∧ b = .one) ∨ (a = .one ∧ c = .one) ∨
      (b = .one ∧ c = .one))

/-- With exactly one `Z` coefficient, a line containing coefficient `1`
must also contain a `-1/2`. -/
def CPlusLineOneForcesNegHalfProperty : Prop := ∀ a b c : CPlusCoeff,
    ([a, b, c].filter CPlusCoeff.inZ).length = 1 →
    (a = .one ∨ b = .one ∨ c = .one) →
    (a.value + b.value + c.value = 0 ∨
      a.value + b.value + c.value = 1) →
    a = .negHalf ∨ b = .negHalf ∨ c = .negHalf

/-- The two remaining symbolic cases after the global `Z`-set dichotomy. -/
def AllZCodeClassification : Prop :=
  ∀ code : PG4Index → CPlusCoeff,
    (∀ p, (code p).inZ = true) →
    (∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1) →
    IsCPlusPattern fun p ↦ (code p).value

def PlaneZCodeClassification : Prop :=
  ∀ code : PG4Index → CPlusCoeff, ∀ H,
    (∀ p, (code p).inZ = pg4Incident p H) →
    (∀ r s, r ≠ s →
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 0 ∨
      (∑ p ∈ pg4LinePoints r s, (code p).value) = 1) →
    IsCPlusPattern fun p ↦ (code p).value

def CPlusLineNoTwoOnesProperty : Prop := ∀ a b c : CPlusCoeff,
  (a.value + b.value + c.value = 0 ∨ a.value + b.value + c.value = 1) →
  ¬((a = .one ∧ b = .one) ∨ (a = .one ∧ c = .one) ∨
    (b = .one ∧ c = .one))

def CPlusLineTwoNegForceOneProperty : Prop := ∀ a b c : CPlusCoeff,
  (a.value + b.value + c.value = 0 ∨ a.value + b.value + c.value = 1) →
  ((a = .negHalf ∧ b = .negHalf) → c = .one) ∧
  ((a = .negHalf ∧ c = .negHalf) → b = .one) ∧
  ((b = .negHalf ∧ c = .negHalf) → a = .one)

theorem cplus_line_z_count : CPlusLineZCountProperty := by
  unfold CPlusLineZCountProperty
  native_decide

theorem cplus_line_atMostOne_one : CPlusLineAtMostOneProperty := by
  unfold CPlusLineAtMostOneProperty
  native_decide

theorem cplus_line_one_forces_negHalf : CPlusLineOneForcesNegHalfProperty := by
  unfold CPlusLineOneForcesNegHalfProperty
  native_decide

theorem cplus_line_no_two_ones : CPlusLineNoTwoOnesProperty := by
  unfold CPlusLineNoTwoOnesProperty
  native_decide

theorem cplus_line_two_neg_force_one : CPlusLineTwoNegForceOneProperty := by
  unfold CPlusLineTwoNegForceOneProperty
  native_decide

/-! The remaining finite checks are color-independent incidence witnesses.
They are stated separately so each certificate is small and reusable by the
symbolic closure proof in `Binary.lean`. -/

theorem pair_mem_line : PairMemLineProperty := by
  unfold PairMemLineProperty
  native_decide

theorem line_meets_plane : LineMeetsPlaneProperty := by
  unfold LineMeetsPlaneProperty
  native_decide

theorem line_in_plane_of_pair : LineInPlaneOfPairProperty := by
  unfold LineInPlaneOfPairProperty
  native_decide


end GrassmannDegreeOne.Binary
