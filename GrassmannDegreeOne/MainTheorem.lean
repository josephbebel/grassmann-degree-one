import GrassmannDegreeOne.ScalarFreeMarkerGluing
import GrassmannDegreeOne.EventualLineDOT
import GrassmannDegreeOne.CoordinateDuality

/-!
# The main coordinate theorem

This module closes the formal proof of Theorem 1.2 for coordinate Grassmann
schemes over an arbitrary finite field.  The affine-Ramsey line theorem gives
the base case, scalar-free marker gluing gives restriction Step 3, and
Grassmannian duality propagates the result across the stable range.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- Every finite field has at least two elements. -/
theorem finiteField_two_le_card : 2 ≤ Nat.card K := by
  have h := Finite.one_lt_card (α := K)
  omega

/-- **Theorem 1.2 (coordinate form).**  Over every finite field, Boolean
degree-one functions on `J_K(n,k)` are trivial once `n` is sufficiently large
and both dimension and codimension are at least two. -/
theorem theorem_1_2_coordinate :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT K n k := by
  have hstep3 : CoordinateRestrictionStep3 K :=
    coordinateRestrictionStep3_scalarFree K
  have hlines : EventuallyLineDOT K :=
    eventuallyLineDOT_of_coordinateRestrictionStep3 K
      (finiteField_two_le_card K) hstep3
  obtain ⟨N, hN⟩ := exists_main_bound_of_eventuallyLineDOT K hlines hstep3
    (coordinateDOTDuality K)
  exact ⟨N, fun n k hn hrange => hN hn hrange⟩

end GrassmannDegreeOne
