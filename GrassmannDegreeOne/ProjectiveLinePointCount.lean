import GrassmannDegreeOne.Restriction

/-! # Points on a finite projective line -/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

abbrev ProjectiveLinePoint (L : Grassmannian K V 2) :=
  Restriction.ContainedPoint L.1

/-- Every projective line over `K` has `|K|+1` points. -/
theorem projectiveLinePoint_card [Fintype (Point K V)]
    (L : Grassmannian K V 2) :
    Fintype.card (ProjectiveLinePoint K V L) = Nat.card K + 1 := by
  calc
    Fintype.card (ProjectiveLinePoint K V L) =
        Nat.card (ProjectiveLinePoint K V L) := by simp
    _ = Nat.card (Point K L.1) :=
      Nat.card_congr (Restriction.pointEquivContained L.1).symm
    _ = Nat.card K + 1 :=
      Projectivization.card_of_finrank_two K L.1 L.2

end GrassmannDegreeOne.GeneralQ
