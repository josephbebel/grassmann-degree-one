import GrassmannDegreeOne.ReflectedFourValueLineMixing

/-!
# Common denominators for the reflected four-value palettes

This file isolates the rational-arithmetic input behind the no-mixing
argument.  Positive-palette values belong to `(1/q) · ℤ`; reflected
values belong to `1/(q+1) + (1/q) · ℤ`.  After summing a line and
clearing denominators, the resulting integer identity implies the
divisibility consumed by `ReflectedFourValueLineMixing`.
-/

namespace GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing

noncomputable section

local instance decidableInCMinus (q : ℕ) (x : ℚ) :
    Decidable (InCMinus q x) := Classical.propDecidable _

/-- The additive lattice `(1/q) · ℤ` inside the rationals. -/
def InQInvLattice (q : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, x = z / q

/-- Every value in the positive four-value palette has denominator dividing
`q`. -/
theorem inQInvLattice_of_inCPlus {q : ℕ} (hq : 0 < q) {x : ℚ}
    (hx : InCPlus q x) : InQInvLattice q x := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨-((q - 1 : ℕ) : ℤ), by norm_num⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨q, by norm_num [hq.ne']⟩

/-- Every value in the reflected palette is a translate of `(1/q) · ℤ`
by `1/(q+1)`. -/
theorem shiftedQInvLattice_of_inCMinus {q : ℕ} (hq : 0 < q) {x : ℚ}
    (hx : InCMinus q x) :
    ∃ z : ℤ, x = 1 / (q + 1 : ℕ) + z / q := by
  rcases hx with ⟨y, hy, rfl⟩
  rcases inQInvLattice_of_inCPlus hq hy with ⟨z, rfl⟩
  exact ⟨-z, by push_cast; ring⟩

/-- The integer identity obtained by clearing the two denominators in a
Boolean line sum.  It is stated separately so the finite-sum bookkeeping can
produce precisely this equation without importing projective geometry.

Here `r` is the number of reflected entries, `z` is the sum of their lattice
coordinates together with the positive coordinates, and `n` is the integral
(in particular Boolean) line sum.
-/
def ClearedReflectedSumIdentity (q r : ℕ) (z n : ℤ) : Prop :=
  (q : ℤ) * (r : ℤ) + ((q + 1 : ℕ) : ℤ) * z =
    (q : ℤ) * ((q + 1 : ℕ) : ℤ) * n

/-- A cleared Boolean line-sum identity gives the desired count
divisibility. -/
theorem divisibility_of_clearedSumIdentity {q r : ℕ} {z n : ℤ}
    (h : ClearedReflectedSumIdentity q r z n) :
    q + 1 ∣ q * r := by
  rw [← Int.natCast_dvd_natCast]
  refine ⟨(q : ℤ) * n - z, ?_⟩
  dsimp [ClearedReflectedSumIdentity] at h
  push_cast at h ⊢
  linear_combination h

/-- The same identity, packaged directly in the modular interface used by
the elementary endpoint lemma. -/
theorem congruence_of_clearedSumIdentity {q r : ℕ} {z n : ℤ}
    (h : ClearedReflectedSumIdentity q r z n) :
    ClearedReflectedCountCongruence q r := by
  exact Nat.dvd_iff_mod_eq_zero.mp (divisibility_of_clearedSumIdentity h)

/-! ## Finite-sum bookkeeping -/

/-- Pointwise membership in the palette union gives a single
coordinate formula.  The indicator records exactly the reflected entries. -/
theorem reflectedPalette_coordinate {q : ℕ} (hq : 0 < q) {x : ℚ}
    (hcover : InCPlus q x ∨ InCMinus q x) :
    ∃ z : ℤ,
      x = (if InCMinus q x then (1 : ℚ) else 0) / (q + 1 : ℕ) + z / q := by
  classical
  by_cases hminus : InCMinus q x
  · rcases shiftedQInvLattice_of_inCMinus hq hminus with ⟨z, hz⟩
    exact ⟨z, by simpa [hminus] using hz⟩
  · have hplus : InCPlus q x := hcover.resolve_right hminus
    rcases inQInvLattice_of_inCPlus hq hplus with ⟨z, hz⟩
    exact ⟨z, by simpa [hminus] using hz⟩

/-- Summing the pointwise coordinate formula separates the number of
reflected entries from one integral lattice coordinate. -/
theorem finite_sum_reflectedPalette_decomposition
    {q : ℕ} (hq : 0 < q) {A : Type*} [Fintype A]
    (x : A → ℚ) (hcover : ∀ a, InCPlus q (x a) ∨ InCMinus q (x a)) :
    ∃ z : ℤ,
      (∑ a, x a) =
        (((Finset.univ.filter (fun a ↦ InCMinus q (x a))).card : ℕ) : ℚ) /
            (q + 1 : ℕ) + z / q := by
  classical
  choose coordinate hcoordinate using
    fun a ↦ reflectedPalette_coordinate hq (hcover a)
  refine ⟨∑ a, coordinate a, ?_⟩
  calc
    (∑ a, x a) = ∑ a,
        ((if InCMinus q (x a) then (1 : ℚ) else 0) / (q + 1 : ℕ) +
          (coordinate a : ℚ) / q) :=
      Finset.sum_congr rfl (fun a _ ↦ hcoordinate a)
    _ = (∑ a, if InCMinus q (x a) then (1 : ℚ) else 0) /
          (q + 1 : ℕ) + (∑ a, (coordinate a : ℚ)) / q := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ = (((Finset.univ.filter (fun a ↦ InCMinus q (x a))).card : ℕ) : ℚ) /
          (q + 1 : ℕ) + (∑ a, coordinate a) / q := by
      rw [Finset.sum_boole, Int.cast_sum]

/-- Clearing denominators in the preceding rational decomposition produces
the integer identity used above. -/
theorem clearedSumIdentity_of_decomposition {q r : ℕ} (hq : 0 < q)
    {z n : ℤ}
    (h : (n : ℚ) = (r : ℚ) / (q + 1 : ℕ) + (z : ℚ) / q) :
    ClearedReflectedSumIdentity q r z n := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hq10 : ((q + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hcleared :
      (q : ℚ) * (r : ℚ) + ((q + 1 : ℕ) : ℚ) * (z : ℚ) =
        (q : ℚ) * ((q + 1 : ℕ) : ℚ) * (n : ℚ) := by
    rw [h]
    field_simp [hq0, hq10]
    <;> ring
  exact_mod_cast hcleared

/-- A Boolean rational sum of values from the two palettes forces the
reflected count divisibility. -/
theorem reflected_count_dvd_of_boolean_sum
    {q : ℕ} (hq : 0 < q) {A : Type*} [Fintype A]
    (x : A → ℚ) (hcover : ∀ a, InCPlus q (x a) ∨ InCMinus q (x a))
    (hboolean : (∑ a, x a) = 0 ∨ (∑ a, x a) = 1) :
    q + 1 ∣ q * (Finset.univ.filter (fun a ↦ InCMinus q (x a))).card := by
  classical
  rcases finite_sum_reflectedPalette_decomposition hq x hcover with ⟨z, hz⟩
  rcases hboolean with hzero | hone
  · apply divisibility_of_clearedSumIdentity
      (z := z) (n := 0)
    apply clearedSumIdentity_of_decomposition hq
    simpa using hzero.symm.trans hz
  · apply divisibility_of_clearedSumIdentity
      (z := z) (n := 1)
    apply clearedSumIdentity_of_decomposition hq
    simpa using hone.symm.trans hz

namespace Geometric

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- The general rational Boolean line-sum hypothesis. -/
def RationalLineSumsBoolean [Fintype (Point K V)]
    (c : Point K V → ℚ) : Prop :=
  ∀ L : Grassmannian K V 2,
    (∑ p : ProjectiveLinePoint K V L, c p.1) = 0 ∨
      (∑ p : ProjectiveLinePoint K V L, c p.1) = 1

/-- Palette cover and Boolean line sums establish the exact divisibility
hypothesis consumed by the geometric no-mixing theorem. -/
theorem reflectedCosetLineDivisibility_of_booleanLineSums
    [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hline : RationalLineSumsBoolean K V c) :
    ReflectedCosetLineDivisibility K V c := by
  intro L
  exact reflected_count_dvd_of_boolean_sum Nat.card_pos
    (fun p : ProjectiveLinePoint K V L ↦ c p.1)
    (fun p ↦ hcover p.1) (hline L)

/-- Boolean line sums give the global reflected-palette dichotomy; only
pointwise palette cover and palette separation remain as inputs. -/
theorem all_coefficients_in_one_reflectedPalette_of_booleanLineSums
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hV : 2 ≤ Module.finrank K V)
    (c : Point K V → ℚ)
    (hdisjoint : ∀ x,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x))
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hline : RationalLineSumsBoolean K V c) :
    (∀ p : Point K V, InCPlus (Nat.card K) (c p)) ∨
      ∀ p : Point K V, InCMinus (Nat.card K) (c p) :=
  all_coefficients_in_one_reflectedPalette K V hV c hdisjoint hcover
    (reflectedCosetLineDivisibility_of_booleanLineSums K V c hcover hline)

end Geometric

end

end GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing
