import GrassmannDegreeOne.FourValueLineTypeBridge
import GrassmannDegreeOne.ProjectiveLinePointCount
import GrassmannDegreeOne.ReflectedFourValueArithmetic

/-!
# Excluding mixtures of the reflected four-value palettes

For `q = |K|`, the positive palette is
`{-(q-1)/q, 0, 1/q, 1}` and the negative palette is its reflection under
`x ↦ 1/(q+1)-x`.  If a projective line contains `r` negative-palette
coefficients, the common-denominator calculation in the paper gives
`q+1 ∣ q*r`.  Since `q` and `q+1` are coprime and the line has `q+1`
points, necessarily `r=0` or `r=q+1`.

This file proves all steps after that divisibility statement.  Thus the only
remaining arithmetic lemma is the finite-sum/common-denominator calculation
turning Boolean line sums into `ReflectedCosetLineDivisibility`.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace ReflectedFourValueLineMixing

abbrev LinePoint (L : Grassmannian K V 2) :=
  ProjectiveLinePoint K V L

/-- Number of points of `L` whose coefficients lie in the reflected
palette. -/
noncomputable def minusCount
    [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) : ℕ := by
  classical
  exact ((Finset.univ : Finset (LinePoint K V L)).filter
    (fun p ↦ InCMinus (Nat.card K) (c p.1))).card

/-- Exact common-denominator consequence still required from the Boolean
line sum.  If `r` entries are in the shifted coset
`1/(q+1) + (1/q)ℤ`, then integrality of the total gives
`q+1 ∣ q*r`. -/
def ReflectedCosetLineDivisibility
    [Fintype (Point K V)] (c : Point K V → ℚ) : Prop :=
  ∀ L : Grassmannian K V 2,
    Nat.card K + 1 ∣ Nat.card K * minusCount K V c L

/-- The divisibility law forces every line to contain either no negative
coefficients or only negative coefficients.  Pointwise palette coverage then
turns the zero case into uniform positivity. -/
theorem line_uniform_of_reflectedCoset
    [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hdiv : ReflectedCosetLineDivisibility K V c)
    (L : Grassmannian K V 2) :
    GeometricTypePropagation.ContainerAll K V c
        (InCPlus (Nat.card K)) L ∨
      GeometricTypePropagation.ContainerAll K V c
        (InCMinus (Nat.card K)) L := by
  classical
  let s : Finset (LinePoint K V L) :=
    Finset.univ.filter (fun p ↦ InCMinus (Nat.card K) (c p.1))
  have hle : minusCount K V c L ≤ Nat.card K + 1 := by
    calc
      minusCount K V c L = s.card := by rfl
      _ ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = Nat.card K + 1 := projectiveLinePoint_card K V L
  rcases count_zero_or_full hle (hdiv L) with hzero | hfull
  · left
    intro p hpL
    rcases hcover p with hpPlus | hpMinus
    · exact hpPlus
    · exfalso
      let pL : LinePoint K V L := ⟨p, hpL⟩
      have hpMem : pL ∈ s := by simp [s, pL, hpMinus]
      have hsEmpty : s = ∅ := by
        apply Finset.card_eq_zero.mp
        exact (show s.card = minusCount K V c L by rfl).trans hzero
      simpa [hsEmpty] using hpMem
  · right
    have hsUniv : s = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have hcard : s.card = (Finset.univ : Finset (LinePoint K V L)).card := by
        calc
          s.card = minusCount K V c L := by rfl
          _ = Nat.card K + 1 := hfull
          _ = Fintype.card (LinePoint K V L) :=
            (projectiveLinePoint_card K V L).symm
          _ = (Finset.univ : Finset (LinePoint K V L)).card := by simp
      exact hcard.ge
    intro p hpL
    let pL : LinePoint K V L := ⟨p, hpL⟩
    have hpMem : pL ∈ s := by simp [hsUniv]
    simpa [s, pL] using hpMem

/-- Consequently the common-denominator divisibility statement implies the
exact no-mixed-lines hypothesis of `FourValueLineTypeBridge`. -/
theorem noMixedLines_of_reflectedCoset
    [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hdisjoint : ∀ x,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x))
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hdiv : ReflectedCosetLineDivisibility K V c) :
    FourValueLineTypeBridge.NoMixedContainer K V (k := 2) c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)) := by
  apply FourValueLineTypeBridge.noMixed_of_container_uniform K V c
    (InCPlus (Nat.card K)) (InCMinus (Nat.card K)) hdisjoint
  exact line_uniform_of_reflectedCoset K V c hcover hdiv

/-- Full global `C₊/C₋` conclusion from the concrete reflected palettes.
Only palette cover, palette separation, and the common-denominator
divisibility law remain as arithmetic inputs. -/
theorem all_coefficients_in_one_reflectedPalette
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hV : 2 ≤ Module.finrank K V)
    (c : Point K V → ℚ)
    (hdisjoint : ∀ x,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x))
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hdiv : ReflectedCosetLineDivisibility K V c) :
    (∀ p : Point K V, InCPlus (Nat.card K) (c p)) ∨
      ∀ p : Point K V, InCMinus (Nat.card K) (c p) :=
  FourValueLineTypeBridge.all_points_one_class_of_line_cover_noMixed
    K V hV c (InCPlus (Nat.card K)) (InCMinus (Nat.card K))
      hdisjoint hcover
      (noMixedLines_of_reflectedCoset K V c hdisjoint hcover hdiv)

end ReflectedFourValueLineMixing

end GrassmannDegreeOne.GeneralQ
