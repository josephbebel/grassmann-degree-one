import GrassmannDegreeOne.ProjectiveLocusGeometry
import GrassmannDegreeOne.ReflectedFourValueDenominator

/-!
# Composition of the post-four-value pipeline

This file combines reflected-palette propagation with the unconditional
projective-locus geometry.  After orienting globally into `C₊` (possibly by
reflecting the coefficients), the zero-one locus is either the whole
projective space or a projective hyperplane.

The present `LineCertificateFamily` interface remembers the `{0,1}` count on
each line, but not which individual nonintegral value occurs at each
remaining point.  Consequently the theorem below reaches the exact locus
dichotomy but cannot yet identify the coefficient vector with one of the
specific trivial-form coefficient vectors.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace PostFourValueComposition

open CPlusZeroOneLocus
open ReflectedFourValueLineMixing

/-- Coefficient reflection induced by Boolean complementation. -/
noncomputable def reflectedCoefficient (c : Point K V → ℚ) : Point K V → ℚ :=
  fun p => 1 / (Nat.card K + 1 : ℕ) - c p

omit [Finite K] in
/-- A reflected-palette coefficient becomes a positive-palette coefficient
after applying the complement reflection. -/
theorem reflectedCoefficient_inCPlus
    {c : Point K V → ℚ} {p : Point K V}
    (hp : InCMinus (Nat.card K) (c p)) :
    InCPlus (Nat.card K) (reflectedCoefficient K V c p) := by
  rcases hp with ⟨y, hy, hcy⟩
  have hreflect : reflectedCoefficient K V c p = y := by
    simp only [reflectedCoefficient]
    rw [hcy]
    ring
  rwa [hreflect]

/-- The unconditional locus theorem sharpened to the exact codimension-zero
or codimension-one alternatives. -/
theorem exists_zeroOne_locus_top_or_hyperplane
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (D : LineCertificateFamily K V c) :
    ∃ S : Submodule K V,
      (∀ p : Point K V,
        InZeroOne (c p) ↔ memSubspace K V p S) ∧
      (S = ⊤ ∨ Module.finrank K S + 1 = Module.finrank K V) := by
  obtain ⟨S, hS, hcodim⟩ :=
    exists_zeroOne_subspace_codim_le_one_unconditional K V hK c D
  exact ⟨S, hS, zero_or_one_codimension K V S hcodim⟩

/-- Full composition after four-value isolation.

Boolean line sums propagate the two reflected palettes to one global
orientation.  In the positive case the zero-one locus of `c` is all points
or a hyperplane; in the negative case the same holds for the reflected
coefficient vector belonging to `1-f`.

The two certificate families are the current line-arithmetic interfaces for
the two possible orientations. -/
theorem oriented_zeroOne_locus_top_or_hyperplane
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hV : 2 ≤ Module.finrank K V)
    (hK : 2 ≤ Nat.card K)
    (c : Point K V → ℚ)
    (hdisjoint : ∀ x,
      ¬(InCPlus (Nat.card K) x ∧ InCMinus (Nat.card K) x))
    (hcover : FourValueLineTypeBridge.CoefficientClassCover K V c
      (InCPlus (Nat.card K)) (InCMinus (Nat.card K)))
    (hline : Geometric.RationalLineSumsBoolean K V c)
    (Dplus : LineCertificateFamily K V c)
    (Dminus : LineCertificateFamily K V (reflectedCoefficient K V c)) :
    ((∀ p : Point K V, InCPlus (Nat.card K) (c p)) ∧
      ∃ S : Submodule K V,
        (∀ p : Point K V,
          InZeroOne (c p) ↔ memSubspace K V p S) ∧
        (S = ⊤ ∨ Module.finrank K S + 1 = Module.finrank K V)) ∨
    ((∀ p : Point K V,
        InCPlus (Nat.card K) (reflectedCoefficient K V c p)) ∧
      ∃ S : Submodule K V,
        (∀ p : Point K V,
          InZeroOne (reflectedCoefficient K V c p) ↔
            memSubspace K V p S) ∧
        (S = ⊤ ∨ Module.finrank K S + 1 = Module.finrank K V)) := by
  rcases Geometric.all_coefficients_in_one_reflectedPalette_of_booleanLineSums
      K V hV c hdisjoint hcover hline with hplus | hminus
  · left
    exact ⟨hplus,
      exists_zeroOne_locus_top_or_hyperplane K V hK c Dplus⟩
  · right
    refine ⟨fun p => reflectedCoefficient_inCPlus K V (hminus p), ?_⟩
    exact exists_zeroOne_locus_top_or_hyperplane K V hK
      (reflectedCoefficient K V c) Dminus

end PostFourValueComposition

end GrassmannDegreeOne.GeneralQ
