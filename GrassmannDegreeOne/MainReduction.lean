import GrassmannDegreeOne.Restriction

/-!
# Arithmetic reduction of the main theorem

This file separates the numerical part of Theorem 1.2 from its two geometric
inputs.  Once degree-one triviality is known eventually for `J_q(a + 2, 2)`,
restriction Step 3 and DOT duality propagate it to every sufficiently large
`J_q(n,k)` in the nondegenerate range.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- Degree-one triviality on the coordinate Grassmannian `J_K(n,k)`. -/
noncomputable def CoordinateDOT (n k : ℕ) : Prop :=
  letI := Fintype.ofFinite (Point K (Fin n → K))
  IsDOT K (Fin n → K) k

/-- Restriction Step 3 in the parameterization `J_K(a;b) = J_K(a+b,b)`. -/
def CoordinateRestrictionStep3 : Prop :=
  ∀ {a b a' : ℕ},
    2 ≤ a → 2 ≤ b → a ≤ a' →
      CoordinateDOT K (a + b) b → CoordinateDOT K (a' + b) b

/-- DOT is preserved by Grassmannian duality. -/
def CoordinateDOTDuality : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    CoordinateDOT K (a + b) b → CoordinateDOT K (b + a) a

/-- The large-dimension base case supplied by the coefficient and Ramsey
argument for lines. -/
def EventuallyLineDOT : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ a : ℕ, A ≤ a → CoordinateDOT K (a + 2) 2

/-- The numerical conclusion of Theorem 1.2 follows formally from the line
base case, restriction Step 3, and duality. -/
theorem exists_main_bound_of_eventuallyLineDOT
    (hbase : EventuallyLineDOT K)
    (hstep3 : CoordinateRestrictionStep3 K)
    (hduality : CoordinateDOTDuality K) :
    ∃ N : ℕ, ∀ {n k : ℕ}, N ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT K n k := by
  obtain ⟨A, hA, hbaseA⟩ := hbase
  refine ⟨2 * A, ?_⟩
  intro n k hn hrange
  have hk : 2 ≤ k := hrange.trans (min_le_left _ _)
  have ha : 2 ≤ n - k := hrange.trans (min_le_right _ _)
  have hkn : k ≤ n := by omega
  let a := n - k
  have hsum : a + k = n := by
    simp [a, Nat.sub_add_cancel hkn]
  have hbase0 : CoordinateDOT K (A + 2) 2 := hbaseA A le_rfl
  by_cases hAa : A ≤ a
  · have h₁ : CoordinateDOT K (a + 2) 2 :=
      hstep3 hA (by omega) hAa hbase0
    have h₂ : CoordinateDOT K (2 + a) a := hduality a 2 (by omega) (by omega) h₁
    have h₃ : CoordinateDOT K (k + a) a :=
      hstep3 (a := 2) (b := a) (a' := k) (by omega) ha hk h₂
    have h₄ : CoordinateDOT K (a + k) k := hduality k a (by omega) (by omega) h₃
    simpa [hsum] using h₄
  · have hAk : A ≤ k := by
      omega
    have h₁ : CoordinateDOT K (k + 2) 2 :=
      hstep3 hA (by omega) hAk hbase0
    have h₂ : CoordinateDOT K (2 + k) k := hduality k 2 (by omega) (by omega) h₁
    have h₃ : CoordinateDOT K (a + k) k :=
      hstep3 (a := 2) (b := k) (a' := a) (by omega) hk ha h₂
    simpa [hsum] using h₃

end GrassmannDegreeOne
