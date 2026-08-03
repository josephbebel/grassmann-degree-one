import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Arithmetic of the reflected four-value palettes

This module contains no projective geometry.  It records the two concrete
palettes and the elementary divisibility argument which turns the number of
negative-palette entries into an all-or-none conclusion.
-/

namespace GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing

/-- The four coefficients occurring after zero-reference normalization. -/
def InCPlus (q : ℕ) (x : ℚ) : Prop :=
  x = -((q - 1 : ℕ) : ℚ) / q ∨ x = 0 ∨ x = 1 / q ∨ x = 1

/-- Reflection of `C₊` under the coefficient transformation belonging to
Boolean complementation. -/
def InCMinus (q : ℕ) (x : ℚ) : Prop :=
  ∃ y : ℚ, InCPlus q y ∧ x = 1 / (q + 1 : ℕ) - y

/-- The elementary coprimality step: a divisor of `q*r` coprime to `q`
already divides `r`. -/
theorem count_dvd_of_reflectedCoset
    {q r : ℕ} (hdiv : q + 1 ∣ q * r) : q + 1 ∣ r := by
  have hcop : Nat.Coprime (q + 1) q := by simp
  exact (hcop.dvd_mul_left).mp hdiv

/-- A multiple of `q+1` lying between zero and `q+1` is an endpoint. -/
theorem count_zero_or_full {q r : ℕ}
    (hr : r ≤ q + 1) (hdiv : q + 1 ∣ q * r) :
    r = 0 ∨ r = q + 1 := by
  have hdr : q + 1 ∣ r := count_dvd_of_reflectedCoset hdiv
  rcases Nat.eq_zero_or_pos r with hzero | hpos
  · exact Or.inl hzero
  · exact Or.inr (le_antisymm hr (Nat.le_of_dvd hpos hdr))

/-- A convenient cleared-denominator interface for the missing finite-sum
calculation.  The paper's congruence says precisely that the scaled negative
count vanishes modulo `q+1`. -/
def ClearedReflectedCountCongruence (q r : ℕ) : Prop :=
  q * r % (q + 1) = 0

/-- The cleared congruence is exactly the divisibility statement consumed by
the geometric module. -/
theorem divisibility_of_clearedCongruence {q r : ℕ}
    (h : ClearedReflectedCountCongruence q r) :
    q + 1 ∣ q * r := by
  exact Nat.dvd_of_mod_eq_zero h

/-- Hence the finite-sum calculation can terminate directly in the required
all-or-none count statement. -/
theorem count_zero_or_full_of_clearedCongruence {q r : ℕ}
    (hr : r ≤ q + 1) (h : ClearedReflectedCountCongruence q r) :
    r = 0 ∨ r = q + 1 :=
  count_zero_or_full hr (divisibility_of_clearedCongruence h)

end GrassmannDegreeOne.GeneralQ.ReflectedFourValueLineMixing
