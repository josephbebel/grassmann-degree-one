import GrassmannDegreeOne.Basic
import GrassmannDegreeOne.BinaryFinite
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
  simp [Finset.card_eq_sum_ones]

/-- The symbolic form of the paper's `7N = 15·4` argument. -/
theorem pg4_no_four_in_every_plane : NoFourEveryPlaneProperty := by
  rintro ⟨marked, hfour⟩
  let N := (Finset.univ.filter fun p ↦ marked p = true).card
  have hcount : 7 * N = 60 := by
    calc
      7 * N = ∑ p : PG4Index, if marked p then 7 else 0 := by
        simp [N, card_filter_bool, Finset.mul_sum]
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
        · simp [hp, card_filter_bool]
        · have hp' : marked p = false := Bool.eq_false_of_not_eq_true hp
          simp [hp']
      _ = ∑ r : PG4Index, ∑ p : PG4Index,
          if pg4Incident p r && marked p then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ r : PG4Index,
          (Finset.univ.filter fun p ↦ pg4Incident p r && marked p).card := by
        apply Finset.sum_congr rfl
        intro r _
        simpa [card_filter_bool] using
          (card_filter_bool (fun p : PG4Index ↦ pg4Incident p r && marked p)).symm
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
  exact cplus_line_z_count (code a) (code b) (code c) hsum

abbrev V4 := Fin 4 → ZMod 2
abbrev Point4 := GrassmannDegreeOne.Point (ZMod 2) V4
abbrev Line4 := GrassmannDegreeOne.Grassmannian (ZMod 2) V4 2
abbrev Plane4 := GrassmannDegreeOne.Grassmannian (ZMod 2) V4 3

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
