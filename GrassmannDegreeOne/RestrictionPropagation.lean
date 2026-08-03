import GrassmannDegreeOne.Restriction
import GrassmannDegreeOne.GrassmannConnectivity

/-!
# Propagating local restriction data

This file formalizes the graph-theoretic part of the restriction argument.
The restriction table and uniqueness of trivial presentations are not assumed:
their conclusions occur as explicit edge hypotheses.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

/-- The two classes used in the restriction table. -/
inductive RestrictionPolarity where
  | positive
  | negative
  deriving DecidableEq

namespace RestrictionPolarity

/-- Complementation interchanges the two restriction-table classes. -/
def flip : RestrictionPolarity → RestrictionPolarity
  | positive => negative
  | negative => positive

@[simp]
theorem flip_flip (s : RestrictionPolarity) : s.flip.flip = s := by
  cases s <;> rfl

end RestrictionPolarity

namespace TrivialForm

/-- The paper's positive forms are `0`, `x_p`, `1-y_r`, and
`1-x_p-y_r`; the other four forms are negative. -/
def polarity {k : ℕ} : TrivialForm 𝔽 V k → RestrictionPolarity
  | zero => .positive
  | one => .negative
  | point _ => .positive
  | pointComplement _ => .negative
  | hyperplane _ => .negative
  | hyperplaneComplement _ => .positive
  | pointHyperplane _ _ _ => .negative
  | pointHyperplaneComplement _ _ _ => .positive

@[simp]
theorem polarity_complement {k : ℕ} (t : TrivialForm 𝔽 V k) :
    polarity 𝔽 V (complement (𝔽 := 𝔽) (V := V) t) =
      (polarity 𝔽 V t).flip := by
  cases t <;> rfl

end TrivialForm

/-- The sign of the point term in the positive decomposition
`alpha + beta`. -/
inductive PointMarkerSign where
  | plus
  | minus
  deriving DecidableEq

/-- An ambient projective point together with the sign of its `x_p` term. -/
structure SignedPointMarker where
  sign : PointMarkerSign
  point : Point 𝔽 V

/-- A chosen trivial presentation of the restriction to one container. -/
structure LocalTrivialization {k n : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) (W : Grassmannian 𝔽 V n) where
  form : TrivialForm 𝔽 W.1 k
  realizes : Restriction.restrict W.1 f = form.eval

/-- Local classification data on every `n`-dimensional container.

The ambient markers are explicit annotations.  Later restriction-table lemmas
will relate them to the point and covector occurring in
`trivialization.form`.  Keeping them explicit avoids choosing a noncanonical
extension of a covector on `W` to the ambient space. -/
structure LocalClassification {k n : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) where
  trivialization : ∀ W : Grassmannian 𝔽 V n, LocalTrivialization 𝔽 V f W
  pointMarker : Grassmannian 𝔽 V n → Option (SignedPointMarker 𝔽 V)
  covectorMarker : Grassmannian 𝔽 V n → Option (Covector 𝔽 V)

/-- The ambient marker choices which accompany a family of local trivial
presentations.  These choices stay separate from local DOT: in particular,
DOT produces a local covector but does not canonically extend it from a
container to the ambient space. -/
structure LocalMarkerAssignment (n : ℕ) where
  pointMarker : Grassmannian 𝔽 V n → Option (SignedPointMarker 𝔽 V)
  covectorMarker : Grassmannian 𝔽 V n → Option (Covector 𝔽 V)

/-- Package the output of local DOT on every `n`-container as a
`LocalClassification`.  The marker assignment is an explicit input and is
copied unchanged, so the point and covector data required by Step 3 are not
lost when the local trivial witnesses are chosen. -/
noncomputable def localClassification_of_localDOT {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    [Fintype (Point 𝔽 V)]
    [∀ W : Grassmannian 𝔽 V n, Fintype (Point 𝔽 W.1)]
    (hDOT : ∀ W : Grassmannian 𝔽 V n,
      GrassmannDegreeOne.IsDOT 𝔽 W.1 k)
    (hbool : IsBoolean 𝔽 V f) (hdegree : HasDegreeOne 𝔽 V f)
    (markers : LocalMarkerAssignment 𝔽 V n) :
    LocalClassification (n := n) 𝔽 V f where
  trivialization W := by
    let htrivial := Restriction.isTrivial_restrict_of_isDOT
      W.1 (hDOT W) hbool hdegree
    exact
      { form := Classical.choose htrivial
        realizes := Classical.choose_spec htrivial }
  pointMarker := markers.pointMarker
  covectorMarker := markers.covectorMarker

@[simp]
theorem localClassification_of_localDOT_pointMarker {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    [Fintype (Point 𝔽 V)]
    [∀ W : Grassmannian 𝔽 V n, Fintype (Point 𝔽 W.1)]
    (hDOT : ∀ W : Grassmannian 𝔽 V n,
      GrassmannDegreeOne.IsDOT 𝔽 W.1 k)
    (hbool : IsBoolean 𝔽 V f) (hdegree : HasDegreeOne 𝔽 V f)
    (markers : LocalMarkerAssignment 𝔽 V n) :
    (localClassification_of_localDOT 𝔽 V hDOT hbool hdegree markers).pointMarker =
      markers.pointMarker := rfl

@[simp]
theorem localClassification_of_localDOT_covectorMarker {k n : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ}
    [Fintype (Point 𝔽 V)]
    [∀ W : Grassmannian 𝔽 V n, Fintype (Point 𝔽 W.1)]
    (hDOT : ∀ W : Grassmannian 𝔽 V n,
      GrassmannDegreeOne.IsDOT 𝔽 W.1 k)
    (hbool : IsBoolean 𝔽 V f) (hdegree : HasDegreeOne 𝔽 V f)
    (markers : LocalMarkerAssignment 𝔽 V n) :
    (localClassification_of_localDOT 𝔽 V hDOT hbool hdegree markers).covectorMarker =
      markers.covectorMarker := rfl

namespace LocalClassification

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

/-- The polarity determined by the chosen local trivial presentation. -/
def localPolarity (data : LocalClassification (n := n) 𝔽 V f)
    (W : Grassmannian 𝔽 V n) : RestrictionPolarity :=
  TrivialForm.polarity 𝔽 W.1 (data.trivialization W).form

/-- The explicit conclusion expected from the adjacent-container part of the
restriction table. -/
def EdgePolarityInvariant
    (data : LocalClassification (n := n) 𝔽 V f) : Prop :=
  ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
    GrassmannGraph.Adjacent 𝔽 V W W' →
      data.localPolarity W = data.localPolarity W'

/-- Adjacent-edge preservation of local type propagates to all containers. -/
theorem localPolarity_eq [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (hedge : data.EdgePolarityInvariant)
    (hnV : n ≤ Module.finrank 𝔽 V) (W W' : Grassmannian 𝔽 V n) :
    data.localPolarity W = data.localPolarity W' :=
  GrassmannGraph.localInvariant_constant_finiteDimensional 𝔽 V hnV
    data.localPolarity hedge W W'

/-- Hence there is one global polarity shared by every local restriction. -/
theorem exists_uniformPolarity [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (hedge : data.EdgePolarityInvariant)
    (hnV : n ≤ Module.finrank 𝔽 V) :
    ∃ s : RestrictionPolarity, ∀ W : Grassmannian 𝔽 V n,
      data.localPolarity W = s := by
  obtain ⟨U, hU⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽 V n hnV
  let W₀ : Grassmannian 𝔽 V n := ⟨U, hU⟩
  refine ⟨data.localPolarity W₀, fun W => ?_⟩
  exact data.localPolarity_eq hedge hnV W W₀

/-- A fixed ambient signed point marker propagates throughout the connected
fixed-point graph.  The iff hypothesis is precisely the marker row of the
restriction table for an adjacent pair. -/
theorem pointMarker_propagates
    (data : LocalClassification (n := n) 𝔽 V f)
    (hfixed : GrassmannGraph.FixedPointGraphsPreconnected 𝔽 V n)
    (p : Point 𝔽 V) (m : SignedPointMarker 𝔽 V)
    (hedge : ∀ ⦃W W' : GrassmannGraph.fixedPointSet 𝔽 V (k := n) p⦄,
      (GrassmannGraph.fixedPointGraph 𝔽 V (k := n) p).Adj W W' →
        (data.pointMarker W.1 = some m ↔
          data.pointMarker W'.1 = some m))
    (W₀ : GrassmannGraph.fixedPointSet 𝔽 V (k := n) p)
    (hW₀ : data.pointMarker W₀.1 = some m) :
    ∀ W : GrassmannGraph.fixedPointSet 𝔽 V (k := n) p,
      data.pointMarker W.1 = some m := by
  intro W
  have heq :
      (data.pointMarker W₀.1 = some m) =
        (data.pointMarker W.1 = some m) :=
    GrassmannGraph.localInvariant_constant_on_fixedPoint 𝔽 V hfixed p
      (fun X => data.pointMarker X.1 = some m)
      (fun ⦃X Y⦄ h => propext (hedge (W := X) (W' := Y) h)) W₀ W
  exact Eq.mp heq hW₀

/-- A fixed ambient covector marker propagates throughout the connected graph
of containers on which that covector is nonvanishing. -/
theorem covectorMarker_propagates
    (data : LocalClassification (n := n) 𝔽 V f) (r : Covector 𝔽 V)
    (hconn :
      (GrassmannGraph.nonvanishingGraph 𝔽 V (k := n) r).Preconnected)
    (hedge : ∀ ⦃W W' : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r⦄,
      (GrassmannGraph.nonvanishingGraph 𝔽 V (k := n) r).Adj W W' →
        (data.covectorMarker W.1 = some r ↔
          data.covectorMarker W'.1 = some r))
    (W₀ : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r)
    (hW₀ : data.covectorMarker W₀.1 = some r) :
    ∀ W : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r,
      data.covectorMarker W.1 = some r := by
  intro W
  have heq :
      (data.covectorMarker W₀.1 = some r) =
        (data.covectorMarker W.1 = some r) :=
    GrassmannGraph.localInvariant_constant_on_nonvanishing 𝔽 V hconn
      (fun X => data.covectorMarker X.1 = some r)
      (fun ⦃X Y⦄ h => propext (hedge (W := X) (W' := Y) h)) W₀ W
  exact Eq.mp heq hW₀

/-- The geometric hypotheses already used in the paper imply the connectivity
needed by `covectorMarker_propagates`. -/
theorem covectorMarker_propagates_of_fixedPoint
    (data : LocalClassification (n := n) 𝔽 V f)
    (hfixed : GrassmannGraph.FixedPointGraphsPreconnected 𝔽 V n)
    (hext : GrassmannGraph.HasPairPointExtension 𝔽 V n)
    (r : Covector 𝔽 V)
    (hedge : ∀ ⦃W W' : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r⦄,
      (GrassmannGraph.nonvanishingGraph 𝔽 V (k := n) r).Adj W W' →
        (data.covectorMarker W.1 = some r ↔
          data.covectorMarker W'.1 = some r))
    (W₀ : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r)
    (hW₀ : data.covectorMarker W₀.1 = some r) :
    ∀ W : GrassmannGraph.nonvanishingSet 𝔽 V (k := n) r,
      data.covectorMarker W.1 = some r := by
  exact covectorMarker_propagates data r
    (GrassmannGraph.nonvanishingGraph_preconnected_of_fixedPoint
      𝔽 V hfixed hext r) hedge W₀ hW₀

end LocalClassification

end GrassmannDegreeOne
