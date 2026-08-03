import GrassmannDegreeOne.RestrictionCommonIntersection

/-!
# Canonical local markers and the codimension-one Step 3 boundary

Ambient extensions of local covectors are not canonical.  This file therefore
extracts intrinsic markers directly from each chosen local `TrivialForm` and
separates their automatic realization from any later ambient gluing choice.

It also isolates the only extra uniqueness statement needed to extend
restriction Step 3 from `k + 3 ≤ n` to the boundary `k + 2 ≤ n`.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uₑ uᵥ

variable (𝔽 : Type uₑ) [Field 𝔽]
variable (V : Type uᵥ) [AddCommGroup V] [Module 𝔽 V]

namespace TrivialForm

/-- The point marker intrinsically carried by a trivial form. -/
def canonicalPointMarker {k : ℕ} :
    TrivialForm 𝔽 V k → Option (PointMarkerSign × Point 𝔽 V)
  | .zero | .one | .hyperplane _ | .hyperplaneComplement _ => none
  | .point p | .pointHyperplane p _ _ => some (.plus, p)
  | .pointComplement p | .pointHyperplaneComplement p _ _ => some (.minus, p)

/-- The covector marker intrinsically carried by a trivial form. -/
def canonicalCovectorMarker {k : ℕ} :
    TrivialForm 𝔽 V k → Option (Covector 𝔽 V)
  | .zero | .one | .point _ | .pointComplement _ => none
  | .hyperplane r | .hyperplaneComplement r => some r
  | .pointHyperplane _ r _ | .pointHyperplaneComplement _ r _ => some r

/-- A point marker is realized by exactly the constructors containing that
signed point.  The constructor proof fields are intentionally existential. -/
def PointMarkerRealized {k : ℕ} (t : TrivialForm 𝔽 V k)
    (m : PointMarkerSign × Point 𝔽 V) : Prop :=
  match m.1 with
  | .plus =>
      t = .point m.2 ∨
        ∃ r h, t = .pointHyperplane m.2 r h
  | .minus =>
      t = .pointComplement m.2 ∨
        ∃ r h, t = .pointHyperplaneComplement m.2 r h

/-- A covector marker is realized by exactly the constructors containing that
covector. -/
def CovectorMarkerRealized {k : ℕ} (t : TrivialForm 𝔽 V k)
    (r : Covector 𝔽 V) : Prop :=
  t = .hyperplane r ∨ t = .hyperplaneComplement r ∨
    (∃ p h, t = .pointHyperplane p r h) ∨
    ∃ p h, t = .pointHyperplaneComplement p r h

theorem canonicalPointMarker_realizes {k : ℕ}
    (t : TrivialForm 𝔽 V k) (m : PointMarkerSign × Point 𝔽 V)
    (hmarker : canonicalPointMarker 𝔽 V t = some m) :
    PointMarkerRealized 𝔽 V t m := by
  cases t <;>
    simp_all [canonicalPointMarker, PointMarkerRealized] <;>
    subst m <;>
    simp_all [PointMarkerRealized]

theorem canonicalCovectorMarker_realizes {k : ℕ}
    (t : TrivialForm 𝔽 V k) (r : Covector 𝔽 V)
    (hmarker : canonicalCovectorMarker 𝔽 V t = some r) :
    CovectorMarkerRealized 𝔽 V t r := by
  cases t <;>
    simp_all [canonicalCovectorMarker, CovectorMarkerRealized] <;>
    subst r <;>
    simp_all [CovectorMarkerRealized]

/-- The one-spare-dimension uniqueness statement missing from the current
geometric separation argument.  It concerns `k`-hyperplanes in a
`(k+1)`-dimensional space and is the smallest evaluation lemma needed at the
`n = k+2` Step 3 boundary. -/
def CodimensionOnePolarityUnique (universeWitness : Type uᵥ) (k : ℕ) : Prop :=
  ∀ (M : Type uᵥ) [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M],
    Module.finrank 𝔽 M = k + 1 → PolarityUnique 𝔽 M k

/-- Finite-field reduction of the boundary problem to one numerical
incidence statement.  The support is taken among the `k`-hyperplanes of a
`(k+1)`-space.

For a field of order `q`, the four possible positive support sizes are
`0`, `[k]_q`, `[k+1]_q - 1`, and `q^k - 1`; the four negative sizes are
`[k+1]_q`, `q^k`, `1`, and `[k]_q + 1`.  For `k ≥ 2` these lists are disjoint.
Thus this predicate reduces the boundary to standard projective incidence
counts rather than another geometric separation matrix. -/
def CodimensionOneSupportCardinalitySeparated [Finite 𝔽]
    (universeWitness : Type uᵥ) (k : ℕ) : Prop :=
  ∀ (M : Type uᵥ) [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M],
    Module.finrank 𝔽 M = k + 1 →
      ∀ t s : TrivialForm 𝔽 M k,
        polarity 𝔽 M t ≠ polarity 𝔽 M s →
          Nat.card {W : Grassmannian 𝔽 M k //
            eval (𝔽 := 𝔽) (V := M) t W = 1} ≠
          Nat.card {W : Grassmannian 𝔽 M k //
            eval (𝔽 := 𝔽) (V := M) s W = 1}

/-- Distinct support cardinalities give boundary polarity uniqueness. -/
theorem codimensionOnePolarityUnique_of_supportCardinalitySeparated
    [Finite 𝔽] {k : ℕ}
    (hcard : CodimensionOneSupportCardinalitySeparated 𝔽 V k) :
    CodimensionOnePolarityUnique 𝔽 V k := by
  intro M _ _ _ hdim t s heval
  by_contra hpol
  apply hcard M hdim t s hpol
  let e :
      {W : Grassmannian 𝔽 M k //
        eval (𝔽 := 𝔽) (V := M) t W = 1} ≃
      {W : Grassmannian 𝔽 M k //
        eval (𝔽 := 𝔽) (V := M) s W = 1} := {
    toFun W := ⟨W.1, (heval W.1).symm.trans W.2⟩
    invFun W := ⟨W.1, (heval W.1).trans W.2⟩
    left_inv W := by cases W; rfl
    right_inv W := by cases W; rfl
  }
  exact Nat.card_congr e

end TrivialForm

/-- A local classification with no arbitrary marker annotations.  Both
markers below are definitions extracted from its chosen trivial forms. -/
structure CoherentLocalClassification {k n : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) where
  trivialization : ∀ W : Grassmannian 𝔽 V n,
    LocalTrivialization 𝔽 V f W

namespace CoherentLocalClassification

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

def pointMarker (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (W : Grassmannian 𝔽 V n) :
    Option (PointMarkerSign × Point 𝔽 W.1) :=
  TrivialForm.canonicalPointMarker 𝔽 W.1 (data.trivialization W).form

def covectorMarker (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (W : Grassmannian 𝔽 V n) : Option (Covector 𝔽 W.1) :=
  TrivialForm.canonicalCovectorMarker 𝔽 W.1 (data.trivialization W).form

theorem pointMarker_realizes
    (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (W : Grassmannian 𝔽 V n) (m : PointMarkerSign × Point 𝔽 W.1)
    (h : data.pointMarker W = some m) :
    TrivialForm.PointMarkerRealized 𝔽 W.1
      (data.trivialization W).form m :=
  TrivialForm.canonicalPointMarker_realizes 𝔽 W.1
    (data.trivialization W).form m h

theorem covectorMarker_realizes
    (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (W : Grassmannian 𝔽 V n) (r : Covector 𝔽 W.1)
    (h : data.covectorMarker W = some r) :
    TrivialForm.CovectorMarkerRealized 𝔽 W.1
      (data.trivialization W).form r :=
  TrivialForm.canonicalCovectorMarker_realizes 𝔽 W.1
    (data.trivialization W).form r h

/-- Forget intrinsic marker coherence when using the existing restriction and
connectivity API.  No ambient marker extension is chosen. -/
def toLocalClassification
    (data : CoherentLocalClassification (n := n) 𝔽 V f) :
    LocalClassification (n := n) 𝔽 V f where
  trivialization := data.trivialization
  pointMarker := fun _ => none
  covectorMarker := fun _ => none

/-- Local equality with one ambient trivial form reconstructs the global
function.  This is the marker-gluing endpoint: once propagated intrinsic
markers have been lifted to an ambient form, no further classification
argument is needed. -/
theorem isTrivial_of_ambientReconstruction
    [FiniteDimensional 𝔽 V]
    (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (hkn : k ≤ n) (hnV : n ≤ Module.finrank 𝔽 V)
    (t : TrivialForm 𝔽 V k)
    (hreconstruct : ∀ W : Grassmannian 𝔽 V n,
      Restriction.restrict W.1 (TrivialForm.eval (𝔽 := 𝔽) (V := V) t) =
        TrivialForm.eval (𝔽 := 𝔽) (V := W.1)
          (data.trivialization W).form) :
    IsTrivial 𝔽 V f := by
  refine ⟨t, funext fun X => ?_⟩
  obtain ⟨U, hXU, hUdim⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 V
      X.1 n (by rw [X.2]; exact hkn) hnV
  let W : Grassmannian 𝔽 V n := ⟨U, hUdim⟩
  let Y : Grassmannian 𝔽 U k :=
    ⟨X.1.comap U.subtype,
      (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.2⟩
  have hinclude : Restriction.includeGrassmannian U Y = X := by
    apply Subtype.ext
    simpa [Y, Restriction.includeGrassmannian,
      Submodule.map_comap_subtype, inf_of_le_right hXU]
  have hf := congrFun (data.trivialization W).realizes Y
  have ht := congrFun (hreconstruct W) Y
  rw [Restriction.restrict, hinclude] at hf ht
  exact hf.trans ht.symm

end CoherentLocalClassification

namespace RestrictionTable

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

/-- Step 3 down to `k + 2 ≤ n`, conditional only on the isolated
one-spare-dimension polarity lemma.  In the stable branch the already-proved
two-spare-dimension theorem is used unchanged. -/
theorem coordinateRestrictionStep3_of_codimensionOnePolarityUnique
    [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hboundary : TrivialForm.CodimensionOnePolarityUnique 𝔽 V k) :
    data.EdgePolarityInvariant := by
  intro W W' hWW'
  let P := CommonIntersectionPresentations.ofRestrictionTable data W W'
  have hdim := finrank_leftIntersection_of_adjacent
    (𝔽 := 𝔽) (V := V) hWW'
  have hunique : TrivialForm.PolarityUnique 𝔽
      (leftIntersection 𝔽 V W W') k := by
    by_cases hstable : k + 3 ≤ n
    · exact TrivialForm.polarityUnique_of_dimensionBounds 𝔽
        (leftIntersection 𝔽 V W W') h2k (by omega)
    · unfold TrivialForm.CodimensionOnePolarityUnique at hboundary
      exact hboundary (↥(leftIntersection 𝔽 V W W')) (by omega)
  exact edgePolarity_eq_of_common_presentations data hWW'
    P.leftForm P.rightForm hunique P.evaluationsEqual
    P.left_polarity P.right_polarity

/-- Finite-field Step 3 phrased using only the remaining support-cardinality
calculation on projective hyperplanes. -/
theorem coordinateRestrictionStep3_of_supportCardinalitySeparated
    [Finite 𝔽] [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hcard : TrivialForm.CodimensionOneSupportCardinalitySeparated 𝔽 V k) :
    data.EdgePolarityInvariant :=
  coordinateRestrictionStep3_of_codimensionOnePolarityUnique
    data h2k hkn
      (TrivialForm.codimensionOnePolarityUnique_of_supportCardinalitySeparated
        𝔽 V hcard)

/-- The coherent classification inherits the boundary-reduced Step 3 theorem
after forgetting only the unavailable ambient extensions of its markers. -/
theorem coordinateRestrictionStep3_of_coherentLocalClassification
    [FiniteDimensional 𝔽 V]
    (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hboundary : TrivialForm.CodimensionOnePolarityUnique 𝔽 V k) :
    data.toLocalClassification.EdgePolarityInvariant :=
  coordinateRestrictionStep3_of_codimensionOnePolarityUnique
    data.toLocalClassification h2k hkn hboundary

/-- Consequently the canonically marked local forms have one polarity on all
containers.  This is the first input to ambient marker reconstruction. -/
theorem exists_uniformPolarity_of_coherentLocalClassification
    [FiniteDimensional 𝔽 V]
    (data : CoherentLocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hnV : n ≤ Module.finrank 𝔽 V)
    (hboundary : TrivialForm.CodimensionOnePolarityUnique 𝔽 V k) :
    ∃ s : RestrictionPolarity, ∀ W : Grassmannian 𝔽 V n,
      data.toLocalClassification.localPolarity W = s :=
  data.toLocalClassification.exists_uniformPolarity
    (coordinateRestrictionStep3_of_coherentLocalClassification
      data h2k hkn hboundary) hnV

end RestrictionTable

end GrassmannDegreeOne
