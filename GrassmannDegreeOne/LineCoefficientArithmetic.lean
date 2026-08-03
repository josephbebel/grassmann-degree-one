import Mathlib.Tactic

/-!
# Arithmetic of the four-value line palette

This is the numerical core of the line-pattern lemma in Step 2.  The modular
part of that argument says that the number of nonintegral coefficients on a
projective line is either zero or `q`; the theorem below turns that fact and
the Boolean line sum into the six possible multiplicity vectors.
-/

namespace GrassmannDegreeOne.GeneralQ

/-- Multiplicity classification for coefficients
`-(q-1)/q`, `1/q`, `1`, and `0` on a line of `q+1` points.

`a,b,c,d` are their respective multiplicities and `eps` is the Boolean value
of the line. -/
theorem fourValue_lineMultiplicity
    {q a b c d eps : ℕ}
    (hq : 2 ≤ q)
    (htotal : a + b + c + d = q + 1)
    (heps : eps = 0 ∨ eps = 1)
    (hsum : b + q * c = (q - 1) * a + q * eps)
    (hmod : a + b = 0 ∨ a + b = q) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = q + 1) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = q) ∨
    (a = 0 ∧ b = q ∧ c = 0 ∧ d = 1) ∨
    (a = 1 ∧ b = q - 1 ∧ c = 0 ∧ d = 1) ∨
    (a = 1 ∧ b = q - 1 ∧ c = 1 ∧ d = 0) ∨
    (a = 2 ∧ b = q - 2 ∧ c = 1 ∧ d = 0) := by
  have hdist : (q - 1) * a + a = q * a := by
    calc
      (q - 1) * a + a = ((q - 1) + 1) * a := by ring
      _ = q * a := by rw [Nat.sub_add_cancel (by omega)]
  rcases heps with rfl | rfl
  · rcases hmod with hab | hab
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      simp only [Nat.mul_zero, zero_add, add_zero] at hsum
      have hc : c = 0 := by
        exact (Nat.mul_eq_zero.mp hsum).resolve_left (by omega)
      left
      omega
    · have hmul : q * (1 + c) = q * a := by
        have hleft : q * (1 + c) = q + q * c := by ring
        omega
      have hac : 1 + c = a := Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hcd : c + d = 1 := by omega
      rcases Nat.eq_zero_or_pos c with hc | hc
      · right; right; right; left
        omega
      · right; right; right; right; right
        omega
  · rcases hmod with hab | hab
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      simp only [Nat.mul_zero, zero_add, add_zero] at hsum
      have hc : c = 1 := by
        exact Nat.eq_of_mul_eq_mul_left (by omega) hsum
      right; left
      omega
    · have hmul : q * (1 + c) = q * (a + 1) := by
        have hleft : q * (1 + c) = q + q * c := by ring
        have hright : q * (a + 1) = q * a + q := by ring
        omega
      have hac : 1 + c = a + 1 :=
        Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hcd : c + d = 1 := by omega
      rcases Nat.eq_zero_or_pos c with hc | hc
      · right; right; left
        omega
      · right; right; right; right; left
        omega

end GrassmannDegreeOne.GeneralQ
