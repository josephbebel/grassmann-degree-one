import GrassmannDegreeOne.BinaryAllParameters
import GrassmannDegreeOne.ScalarFreeMarkerGluing
import GrassmannDegreeOne.CoordinateDuality

/-!
# The sharp binary main theorem

This module extracts the `q = 2` specialization of the main theorem with the
optimal bound `N(2) = 4`.  Proposition 5.1 supplies `J₂(4,2)`; unconditional
restriction Step 3 and coordinate duality propagate this base case throughout
the nondegenerate range.
-/

namespace GrassmannDegreeOne

/-- Over `𝔽₂`, every coordinate Grassmann scheme in the nondegenerate range is
degree-one trivial.  The numerical hypothesis already forces `4 ≤ n`. -/
theorem binary_coordinateDOT_of_min_two {n k : ℕ}
    (hrange : 2 ≤ min k (n - k)) :
    CoordinateDOT (ZMod 2) n k := by
  have hstep3 : CoordinateRestrictionStep3 (ZMod 2) :=
    coordinateRestrictionStep3_scalarFree (ZMod 2)
  have hduality : CoordinateDOTDuality (ZMod 2) :=
    coordinateDOTDuality (ZMod 2)
  have hbaseBinary : Binary.DegreeOneTrivial 4 2 :=
    Binary.proposition51CoordinateBridge Binary.dot
  have hbase : CoordinateDOT (ZMod 2) (2 + 2) 2 := by
    simpa [Binary.DegreeOneTrivial, CoordinateDOT] using hbaseBinary
  have hk : 2 ≤ k := hrange.trans (min_le_left _ _)
  have ha : 2 ≤ n - k := hrange.trans (min_le_right _ _)
  have hkn : k ≤ n := by omega
  let a := n - k
  have ha' : 2 ≤ a := ha
  have h₁ : CoordinateDOT (ZMod 2) (a + 2) 2 :=
    hstep3 (a := 2) (b := 2) (a' := a) (by omega) (by omega) ha' hbase
  have h₂ : CoordinateDOT (ZMod 2) (2 + a) a :=
    hduality a 2 (by omega) (by omega) h₁
  have h₃ : CoordinateDOT (ZMod 2) (k + a) a :=
    hstep3 (a := 2) (b := a) (a' := k) (by omega) ha' hk h₂
  have h₄ : CoordinateDOT (ZMod 2) (a + k) k :=
    hduality k a (by omega) (by omega) h₃
  simpa [a, Nat.sub_add_cancel hkn] using h₄

/-- **Theorem 1.2 for `q = 2`, with the optimal bound `N(2) = 4`.** -/
theorem theorem_1_2_binary_coordinate :
    ∀ n k : ℕ, 4 ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT (ZMod 2) n k := by
  intro n k _ hrange
  exact binary_coordinateDOT_of_min_two hrange

end GrassmannDegreeOne
