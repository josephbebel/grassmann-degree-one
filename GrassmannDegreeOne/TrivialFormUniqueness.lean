import GrassmannDegreeOne.RestrictionTables

/-!
# Uniqueness of the polarity of a trivial form

This file separates the formal uniqueness argument from the finite-dimensional
extension geometry on which it depends.  The intended geometric theorem says
that, when `2 ≤ k` and `k + 2 ≤ finrank 𝔽 V`, trivial forms of opposite
polarity can be separated by a `k`-subspace.  That extension theorem is not
claimed here: it is recorded as the explicit hypothesis
`OppositePolaritySeparated`.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace TrivialForm

/-- Two presentations have the same value on every `k`-subspace. -/
def EvaluationsEqual {k : ℕ} (t s : TrivialForm 𝔽 V k) : Prop :=
  ∀ W : Grassmannian 𝔽 V k,
    eval (𝔽 := 𝔽) (V := V) t W = eval (𝔽 := 𝔽) (V := V) s W

/-- The desired classification uniqueness statement: the function represented
by a trivial form determines whether that form is positive or negative. -/
def PolarityUnique (k : ℕ) : Prop :=
  ∀ t s : TrivialForm 𝔽 V k,
    EvaluationsEqual 𝔽 V t s → polarity 𝔽 V t = polarity 𝔽 V s

/-- The geometric separation statement needed for polarity uniqueness.

The future finite-dimensional geometry should establish this from
`2 ≤ k` and `k + 2 ≤ finrank 𝔽 V`.  Keeping it explicit prevents the present
file from hiding an unproved subspace-extension argument. -/
def OppositePolaritySeparated (k : ℕ) : Prop :=
  ∀ t s : TrivialForm 𝔽 V k,
    polarity 𝔽 V t ≠ polarity 𝔽 V s →
      ∃ W : Grassmannian 𝔽 V k,
        eval (𝔽 := 𝔽) (V := V) t W ≠ eval (𝔽 := 𝔽) (V := V) s W

/-- Package the expected numerical range together with the still-explicit
geometric separation input. -/
structure GeometricSeparationHypothesis [FiniteDimensional 𝔽 V]
    (k : ℕ) : Prop where
  two_le : 2 ≤ k
  add_two_le_finrank : k + 2 ≤ Module.finrank 𝔽 V
  separates : OppositePolaritySeparated 𝔽 V k

theorem polarityUnique_of_oppositePolaritySeparated {k : ℕ}
    (hsep : OppositePolaritySeparated 𝔽 V k) : PolarityUnique 𝔽 V k := by
  intro t s heval
  by_contra hpol
  obtain ⟨W, hW⟩ := hsep t s hpol
  exact hW (heval W)

theorem GeometricSeparationHypothesis.polarityUnique
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (h : GeometricSeparationHypothesis 𝔽 V k) : PolarityUnique 𝔽 V k :=
  polarityUnique_of_oppositePolaritySeparated 𝔽 V h.separates

/-! ## Elementary indicator separation lemmas

These lemmas are the terminal steps of the geometric argument: once a
`k`-subspace with the stated incidences has been extended, its indicator
values separate the corresponding coordinates.
-/

@[simp]
theorem pointIndicator_eq_one_iff {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    pointIndicator 𝔽 V p W = 1 ↔ memSubspace 𝔽 V p W.1 := by
  classical
  simp [pointIndicator]

@[simp]
theorem pointIndicator_eq_zero_iff {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    pointIndicator 𝔽 V p W = 0 ↔ ¬memSubspace 𝔽 V p W.1 := by
  classical
  simp [pointIndicator]

@[simp]
theorem hyperplaneIndicator_eq_one_iff {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    hyperplaneIndicator 𝔽 V r W = 1 ↔
      W.1 ≤ r.submodule.dualCoannihilator := by
  classical
  simp [hyperplaneIndicator]

@[simp]
theorem hyperplaneIndicator_eq_zero_iff {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    hyperplaneIndicator 𝔽 V r W = 0 ↔
      ¬W.1 ≤ r.submodule.dualCoannihilator := by
  classical
  simp [hyperplaneIndicator]

/-- A subspace containing `p` but not contained in `ker r` separates the two
basic indicators. -/
theorem pointIndicator_ne_hyperplaneIndicator_of_mem_of_not_le {k : ℕ}
    (p : Point 𝔽 V) (r : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hp : memSubspace 𝔽 V p W.1)
    (hr : ¬W.1 ≤ r.submodule.dualCoannihilator) :
    pointIndicator 𝔽 V p W ≠ hyperplaneIndicator 𝔽 V r W := by
  simp [pointIndicator, hyperplaneIndicator, hp, hr]

/-- A subspace omitting `p` and contained in `ker r` separates the same two
indicators in the other direction. -/
theorem pointIndicator_ne_hyperplaneIndicator_of_not_mem_of_le {k : ℕ}
    (p : Point 𝔽 V) (r : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hp : ¬memSubspace 𝔽 V p W.1)
    (hr : W.1 ≤ r.submodule.dualCoannihilator) :
    pointIndicator 𝔽 V p W ≠ hyperplaneIndicator 𝔽 V r W := by
  simp [pointIndicator, hyperplaneIndicator, hp, hr]

/-- Point and complemented-point presentations are separated whenever the
two indicated points have the same incidence with a test subspace. -/
theorem pointIndicator_ne_pointComplement_of_same_incidence {k : ℕ}
    (p q : Point 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hinc : memSubspace 𝔽 V p W.1 ↔ memSubspace 𝔽 V q W.1) :
    pointIndicator 𝔽 V p W ≠ 1 - pointIndicator 𝔽 V q W := by
  classical
  by_cases hp : memSubspace 𝔽 V p W.1
  · have hq := hinc.mp hp
    simp [pointIndicator, hp, hq]
  · have hq : ¬memSubspace 𝔽 V q W.1 := fun h => hp (hinc.mpr h)
    simp [pointIndicator, hp, hq]

/-- Hyperplane and complemented-hyperplane presentations are separated when
the two kernels have the same containment status on a test subspace. -/
theorem hyperplaneIndicator_ne_hyperplaneComplement_of_same_incidence
    {k : ℕ} (r s : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hinc : (W.1 ≤ r.submodule.dualCoannihilator) ↔
      W.1 ≤ s.submodule.dualCoannihilator) :
    hyperplaneIndicator 𝔽 V r W ≠ 1 - hyperplaneIndicator 𝔽 V s W := by
  classical
  by_cases hr : W.1 ≤ r.submodule.dualCoannihilator
  · have hs := hinc.mp hr
    simp [hyperplaneIndicator, hr, hs]
  · have hs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
      fun h => hr (hinc.mpr h)
    simp [hyperplaneIndicator, hr, hs]

end TrivialForm

namespace RestrictionTable

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

/-- Edge comparison after both restrictions have been transported to one
model of the common intersection.  The transport and polarity-preservation
statements remain explicit hypotheses; uniqueness supplies the final step. -/
theorem edgePolarity_eq_of_common_presentations
    (data : LocalClassification (n := n) 𝔽 V f)
    {W W' : Grassmannian 𝔽 V n}
    (_hWW' : GrassmannGraph.Adjacent 𝔽 V W W')
    (left right : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k)
    (hunique : TrivialForm.PolarityUnique 𝔽
      (leftIntersection 𝔽 V W W') k)
    (heval : TrivialForm.EvaluationsEqual 𝔽
      (leftIntersection 𝔽 V W W') left right)
    (hleft : data.localPolarity W =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') left)
    (hright : data.localPolarity W' =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') right) :
    data.localPolarity W = data.localPolarity W' := by
  calc
    data.localPolarity W =
        TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') left := hleft
    _ = TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') right :=
      hunique left right heval
    _ = data.localPolarity W' := hright.symm

/-- A family of common-intersection presentations turns polarity uniqueness
into the edge invariant consumed by the connectivity argument.

The right restriction is assumed already transported to `leftIntersection`;
constructing that transport is a separate linear-equivalence lemma. -/
theorem edgePolarityInvariant_of_common_presentations
    (data : LocalClassification (n := n) 𝔽 V f)
    (hunique : ∀ W W' : Grassmannian 𝔽 V n,
      TrivialForm.PolarityUnique 𝔽 (leftIntersection 𝔽 V W W') k)
    (hcommon : ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
      GrassmannGraph.Adjacent 𝔽 V W W' →
        ∃ left right : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k,
          TrivialForm.EvaluationsEqual 𝔽
              (leftIntersection 𝔽 V W W') left right ∧
            data.localPolarity W =
              TrivialForm.polarity 𝔽
                (leftIntersection 𝔽 V W W') left ∧
            data.localPolarity W' =
              TrivialForm.polarity 𝔽
                (leftIntersection 𝔽 V W W') right) :
    data.EdgePolarityInvariant := by
  intro W W' hWW'
  obtain ⟨left, right, heval, hleft, hright⟩ := hcommon hWW'
  exact edgePolarity_eq_of_common_presentations data hWW' left right
    (hunique W W') heval hleft hright

end RestrictionTable

end GrassmannDegreeOne
