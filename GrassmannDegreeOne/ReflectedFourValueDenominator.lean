import GrassmannDegreeOne.ReflectedFourValueArithmetic

/-!
# Common denominators for the reflected four-value palettes

This file isolates the rational-arithmetic input behind the no-mixing
argument.  Positive-palette values belong to `(1/q) · ℤ`; reflected
values belong to `1/(q+1) + (1/q) · ℤ`.  After summing a line and
clearing denominators, the resulting integer identity implies the
divisibility consumed by `ReflectedFourValueLineMixing`.
-/

namespace GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing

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

end GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing
