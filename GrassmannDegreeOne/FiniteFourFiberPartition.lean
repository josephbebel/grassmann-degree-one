import Mathlib.Tactic

/-!
# Four-fiber partitions of a finite rational-valued function

The two identities here package the finite bookkeeping shared by the
four-value line arguments: the four fiber sizes partition the domain, and
the total sum is the corresponding weighted sum.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators

namespace FiniteFourFiberPartition

variable {A : Type*} [Fintype A]

/-- A finite rational-valued function taking exactly four pairwise distinct
possible values. -/
structure FourFiberData (x : A → ℚ) (u₁ u₂ u₃ u₄ : ℚ) : Prop where
  ne₁₂ : u₁ ≠ u₂
  ne₁₃ : u₁ ≠ u₃
  ne₁₄ : u₁ ≠ u₄
  ne₂₃ : u₂ ≠ u₃
  ne₂₄ : u₂ ≠ u₄
  ne₃₄ : u₃ ≠ u₄
  exhaustive : ∀ a, x a = u₁ ∨ x a = u₂ ∨ x a = u₃ ∨ x a = u₄

noncomputable def fiberCount (x : A → ℚ) (u : ℚ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a => x a = u).card

omit [Fintype A] in
private theorem indicator_partition
    {x : A → ℚ} {u₁ u₂ u₃ u₄ : ℚ}
    (D : FourFiberData x u₁ u₂ u₃ u₄) (a : A) :
    (1 : ℕ) =
      (if x a = u₁ then 1 else 0) +
      (if x a = u₂ then 1 else 0) +
      (if x a = u₃ then 1 else 0) +
      (if x a = u₄ then 1 else 0) := by
  rcases D.exhaustive a with h | h | h | h
  · simp [h, D.ne₁₂, D.ne₁₃, D.ne₁₄]
  · simp [h, D.ne₁₂.symm, D.ne₂₃, D.ne₂₄]
  · simp [h, D.ne₁₃.symm, D.ne₂₃.symm, D.ne₃₄]
  · simp [h, D.ne₁₄.symm, D.ne₂₄.symm, D.ne₃₄.symm]

/-- The four fibers partition the finite domain. -/
theorem card_partition
    {x : A → ℚ} {u₁ u₂ u₃ u₄ : ℚ}
    (D : FourFiberData x u₁ u₂ u₃ u₄) :
    fiberCount x u₁ + fiberCount x u₂ +
      fiberCount x u₃ + fiberCount x u₄ = Fintype.card A := by
  classical
  calc
    fiberCount x u₁ + fiberCount x u₂ +
        fiberCount x u₃ + fiberCount x u₄ =
        ∑ a : A,
          ((if x a = u₁ then 1 else 0) +
            (if x a = u₂ then 1 else 0) +
            (if x a = u₃ then 1 else 0) +
            (if x a = u₄ then 1 else 0)) := by
      simp [fiberCount, Finset.sum_add_distrib, Finset.sum_boole]
    _ = ∑ _a : A, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (indicator_partition D a).symm
    _ = Fintype.card A := by simp

omit [Fintype A] in
private theorem weighted_indicator
    {x : A → ℚ} {u₁ u₂ u₃ u₄ : ℚ}
    (D : FourFiberData x u₁ u₂ u₃ u₄) (a : A) :
    x a =
      (if x a = u₁ then u₁ else 0) +
      (if x a = u₂ then u₂ else 0) +
      (if x a = u₃ then u₃ else 0) +
      (if x a = u₄ then u₄ else 0) := by
  rcases D.exhaustive a with h | h | h | h
  · simp [h, D.ne₁₂, D.ne₁₃, D.ne₁₄]
  · simp [h, D.ne₁₂.symm, D.ne₂₃, D.ne₂₄]
  · simp [h, D.ne₁₃.symm, D.ne₂₃.symm, D.ne₃₄]
  · simp [h, D.ne₁₄.symm, D.ne₂₄.symm, D.ne₃₄.symm]

private theorem sum_indicator_value (x : A → ℚ) (u : ℚ) :
    (∑ a : A, if x a = u then u else 0) = fiberCount x u * u := by
  classical
  rw [← Finset.sum_filter]
  simp [fiberCount]

/-- The total sum is the weighted sum of the four fiber cardinalities. -/
theorem weighted_sum
    {x : A → ℚ} {u₁ u₂ u₃ u₄ : ℚ}
    (D : FourFiberData x u₁ u₂ u₃ u₄) :
    (∑ a : A, x a) =
      fiberCount x u₁ * u₁ + fiberCount x u₂ * u₂ +
        fiberCount x u₃ * u₃ + fiberCount x u₄ * u₄ := by
  classical
  calc
    (∑ a : A, x a) =
        ∑ a : A,
          ((if x a = u₁ then u₁ else 0) +
            (if x a = u₂ then u₂ else 0) +
            (if x a = u₃ then u₃ else 0) +
            (if x a = u₄ then u₄ else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact weighted_indicator D a
    _ = fiberCount x u₁ * u₁ + fiberCount x u₂ * u₂ +
        fiberCount x u₃ * u₃ + fiberCount x u₄ * u₄ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      rw [sum_indicator_value, sum_indicator_value,
        sum_indicator_value, sum_indicator_value]

end FiniteFourFiberPartition

end GrassmannDegreeOne.GeneralQ
