import GrassmannDegreeOne.GeometricLineTypePropagation
import GrassmannDegreeOne.LineCoefficientArithmetic

/-!
# From four-value line arithmetic to a uniform coefficient type

`fourValue_lineMultiplicity` classifies the possible multiplicities once a
line has been placed in one four-value palette.  It does not by itself exclude
a mixture of the two reflected palettes.  This file isolates that exact
remaining local input as `NoMixedContainer`: no one container contains both a
`C₊` coefficient and a `C₋` coefficient.

Pointwise membership in `C₊ ∪ C₋` together with `NoMixedContainer` gives the
uniform-container hypothesis consumed by `GeometricTypePropagation`.  The
existing multiplicity theorem then supplies the complete six-pattern list for
each oriented four-value line.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]
variable (V : Type*) [AddCommGroup V] [Module K V]
variable {A : Type*}

namespace FourValueLineTypeBridge

/-- Every ambient coefficient belongs to at least one of the two local
classes.  In applications this is the output of coefficient quantization and
the preceding affine-Ramsey isolation. -/
def CoefficientClassCover (c : Point K V → A)
    (CPlus CMinus : A → Prop) : Prop :=
  ∀ p : Point K V, CPlus (c p) ∨ CMinus (c p)

/-- The smallest residual line/plane mixing obstruction: a single container
cannot contain one positive coefficient and one negative coefficient. -/
def NoMixedContainer {k : ℕ} (c : Point K V → A)
    (CPlus CMinus : A → Prop) : Prop :=
  ∀ (W : Grassmannian K V k) (p q : Point K V),
    memSubspace K V p W.1 → memSubspace K V q W.1 →
      ¬(CPlus (c p) ∧ CMinus (c q))

/-- Cover plus absence of a mixed pair forces every container to be
uniformly positive or uniformly negative. -/
theorem container_uniform_of_cover_noMixed {k : ℕ}
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hcover : CoefficientClassCover K V c CPlus CMinus)
    (hnomix : NoMixedContainer K V (k := k) c CPlus CMinus)
    (W : Grassmannian K V k) :
    GeometricTypePropagation.ContainerAll K V c CPlus W ∨
      GeometricTypePropagation.ContainerAll K V c CMinus W := by
  classical
  by_cases hplus : GeometricTypePropagation.ContainerAll K V c CPlus W
  · exact Or.inl hplus
  · right
    rw [GeometricTypePropagation.ContainerAll] at hplus ⊢
    push Not at hplus
    obtain ⟨p, hpW, hpNotPlus⟩ := hplus
    have hpMinus : CMinus (c p) := (hcover p).resolve_left hpNotPlus
    intro q hqW
    exact (hcover q).resolve_left fun hqPlus ↦
      hnomix W q p hqW hpW ⟨hqPlus, hpMinus⟩

/-- Conversely, a uniform-container dichotomy and disjointness prohibit a
mixed pair. -/
theorem noMixed_of_container_uniform {k : ℕ}
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (huniform : ∀ W : Grassmannian K V k,
      GeometricTypePropagation.ContainerAll K V c CPlus W ∨
        GeometricTypePropagation.ContainerAll K V c CMinus W) :
    NoMixedContainer K V (k := k) c CPlus CMinus := by
  intro W p q hpW hqW hpq
  rcases huniform W with hplus | hminus
  · exact hdisjoint (c q) ⟨hplus q hqW, hpq.2⟩
  · exact hdisjoint (c p) ⟨hpq.1, hminus p hpW⟩

/-- Under cover and disjointness, the residual no-mixing statement is
exactly equivalent to the desired local uniformity statement. -/
theorem noMixed_iff_container_uniform {k : ℕ}
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (hcover : CoefficientClassCover K V c CPlus CMinus) :
    NoMixedContainer K V (k := k) c CPlus CMinus ↔
      ∀ W : Grassmannian K V k,
        GeometricTypePropagation.ContainerAll K V c CPlus W ∨
          GeometricTypePropagation.ContainerAll K V c CMinus W := by
  constructor
  · exact fun hnomix W ↦
      container_uniform_of_cover_noMixed K V c CPlus CMinus
        hcover hnomix W
  · exact noMixed_of_container_uniform K V c CPlus CMinus hdisjoint

/-- Construct the exact `TwoClassContainerData` interface used by geometric
propagation. -/
theorem twoClassContainerData_of_cover_noMixed {k : ℕ}
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (hcover : CoefficientClassCover K V c CPlus CMinus)
    (hnomix : NoMixedContainer K V (k := k) c CPlus CMinus) :
    GeometricTypePropagation.TwoClassContainerData
      K V c CPlus CMinus (k := k) where
  disjoint := hdisjoint
  container_uniform :=
    container_uniform_of_cover_noMixed K V c CPlus CMinus hcover hnomix

/-- Once the no-mixing statement is available on every `k`-container, the
geometric theorem propagates it globally. -/
theorem all_points_one_class_of_cover_noMixed {k : ℕ}
    [FiniteDimensional K V]
    (hk : 2 ≤ k) (hkV : k ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (hcover : CoefficientClassCover K V c CPlus CMinus)
    (hnomix : NoMixedContainer K V (k := k) c CPlus CMinus) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) :=
  GeometricTypePropagation.all_points_plus_or_all_points_minus
    K V hk hkV c CPlus CMinus
      (twoClassContainerData_of_cover_noMixed
        K V c CPlus CMinus hdisjoint hcover hnomix)

/-- Line specialization of the bridge. -/
theorem all_points_one_class_of_line_cover_noMixed
    [FiniteDimensional K V]
    (hV : 2 ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (hcover : CoefficientClassCover K V c CPlus CMinus)
    (hnomix : NoMixedContainer K V (k := 2) c CPlus CMinus) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) :=
  all_points_one_class_of_cover_noMixed K V (k := 2)
    (by omega) hV c CPlus CMinus hdisjoint hcover hnomix

/-- Plane specialization of the bridge. -/
theorem all_points_one_class_of_plane_cover_noMixed
    [FiniteDimensional K V]
    (hV : 3 ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (hdisjoint : ∀ x, ¬(CPlus x ∧ CMinus x))
    (hcover : CoefficientClassCover K V c CPlus CMinus)
    (hnomix : NoMixedContainer K V (k := 3) c CPlus CMinus) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) :=
  all_points_one_class_of_cover_noMixed K V (k := 3)
    (by omega) hV c CPlus CMinus hdisjoint hcover hnomix

/-! ## The four-value multiplicity certificate -/

/-- The numerical data attached to one oriented four-value projective line.
The four multiplicities correspond respectively to
`-(q-1)/q`, `1/q`, `1`, and `0`; `eps` is the Boolean line value. -/
structure FourValueLineArithmetic (q : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  eps : ℕ
  total : a + b + c + d = q + 1
  booleanValue : eps = 0 ∨ eps = 1
  clearedSum : b + q * c = (q - 1) * a + q * eps
  nonintegralCount : a + b = 0 ∨ a + b = q

/-- The existing arithmetic theorem turns an oriented line certificate into
the complete six possible multiplicity patterns. -/
theorem FourValueLineArithmetic.classification {q : ℕ} (hq : 2 ≤ q)
    (D : FourValueLineArithmetic q) :
    (D.a = 0 ∧ D.b = 0 ∧ D.c = 0 ∧ D.d = q + 1) ∨
    (D.a = 0 ∧ D.b = 0 ∧ D.c = 1 ∧ D.d = q) ∨
    (D.a = 0 ∧ D.b = q ∧ D.c = 0 ∧ D.d = 1) ∨
    (D.a = 1 ∧ D.b = q - 1 ∧ D.c = 0 ∧ D.d = 1) ∨
    (D.a = 1 ∧ D.b = q - 1 ∧ D.c = 1 ∧ D.d = 0) ∨
    (D.a = 2 ∧ D.b = q - 2 ∧ D.c = 1 ∧ D.d = 0) :=
  fourValue_lineMultiplicity hq D.total D.booleanValue
    D.clearedSum D.nonintegralCount

/-- Per-container arithmetic certificates after each container's `C₊` or
`C₋` orientation has been chosen and, in the negative case, reflected into
the standard four-value palette. -/
structure OrientedFourValueLineArithmetic (q : ℕ) where
  certificate : Grassmannian K V 2 → FourValueLineArithmetic q

/-- Every oriented container inherits the six-pattern multiplicity
classification, on either side of the reflection. -/
theorem oriented_fourValue_classification {q : ℕ} (hq : 2 ≤ q)
    (R : OrientedFourValueLineArithmetic K V q)
    (W : Grassmannian K V 2) :
    let P := R.certificate W
    (P.a = 0 ∧ P.b = 0 ∧ P.c = 0 ∧ P.d = q + 1) ∨
      (P.a = 0 ∧ P.b = 0 ∧ P.c = 1 ∧ P.d = q) ∨
      (P.a = 0 ∧ P.b = q ∧ P.c = 0 ∧ P.d = 1) ∨
      (P.a = 1 ∧ P.b = q - 1 ∧ P.c = 0 ∧ P.d = 1) ∨
      (P.a = 1 ∧ P.b = q - 1 ∧ P.c = 1 ∧ P.d = 0) ∨
      (P.a = 2 ∧ P.b = q - 2 ∧ P.c = 1 ∧ P.d = 0) := by
  dsimp only
  exact (R.certificate W).classification hq

end FourValueLineTypeBridge

end GrassmannDegreeOne.GeneralQ
