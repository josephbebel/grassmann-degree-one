import GrassmannDegreeOne.TrivialFormUniqueness

/-!
# Common-intersection presentations for restriction Step 3

For adjacent `n`-subspaces, this file expresses both local restrictions on
the left-hand model of their common `(n-1)`-intersection.  Once a transported
right presentation is supplied, polarity uniqueness gives the edge invariant
required by `RestrictionPropagation`.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace RestrictionTable

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

/-- Include a `k`-subspace of the left model of `W ∩ W'` back into the
ambient space. -/
def commonAmbientGrassmannian (W W' : Grassmannian 𝔽 V n)
    (X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k) :
    Grassmannian 𝔽 V k :=
  Restriction.includeGrassmannian W.1
    (Restriction.includeGrassmannian (leftIntersection 𝔽 V W W') X)

/-- The two subtype models of `W ∩ W'` are canonically linearly equivalent:
both remember the same ambient vector. -/
def intersectionLinearEquiv (W W' : Grassmannian 𝔽 V n) :
    leftIntersection 𝔽 V W W' ≃ₗ[𝔽]
      rightIntersection 𝔽 V W W' where
  toFun x :=
    ⟨⟨(x.1 : V), x.2.2⟩, x.2⟩
  invFun x :=
    ⟨⟨(x.1 : V), x.2.1⟩, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport a common-intersection Grassmannian point from the left subtype
model to the right subtype model. -/
def transportIntersectionGrassmannian (W W' : Grassmannian 𝔽 V n)
    (X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k) :
    Grassmannian 𝔽 (rightIntersection 𝔽 V W W') k :=
  ⟨X.1.map (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W' :
      leftIntersection 𝔽 V W W' →ₗ[𝔽]
        rightIntersection 𝔽 V W W'),
    (LinearEquiv.finrank_map_eq
      (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W') X.1).trans
      X.2⟩

/-- Include the transported right-model subspace back into the ambient
space.  The equality with `commonAmbientGrassmannian` is isolated in
`RightRestrictionTransport.ambient_compat` below. -/
def rightCommonAmbientGrassmannian (W W' : Grassmannian 𝔽 V n)
    (X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k) :
    Grassmannian 𝔽 V k :=
  Restriction.includeGrassmannian W'.1
    (Restriction.includeGrassmannian (rightIntersection 𝔽 V W W')
      (transportIntersectionGrassmannian (𝔽 := 𝔽) (V := V) W W' X))

/-- The left model of an adjacent intersection has dimension `n - 1`. -/
theorem finrank_leftIntersection_of_adjacent
    {W W' : Grassmannian 𝔽 V n}
    (hWW' : GrassmannGraph.Adjacent 𝔽 V W W') :
    Module.finrank 𝔽 (leftIntersection 𝔽 V W W') = n - 1 := by
  have hmodel :
      Module.finrank 𝔽 (leftIntersection 𝔽 V W W') =
        Module.finrank 𝔽 (W.1 ⊓ W'.1 : Submodule 𝔽 V) := by
    exact (Submodule.comapSubtypeEquivOfLe
      (show (W.1 ⊓ W'.1 : Submodule 𝔽 V) ≤ W.1 from inf_le_left)).finrank_eq
  rw [hmodel]
  have hcodim :
      Module.finrank 𝔽 (W.1 ⊓ W'.1 : Submodule 𝔽 V) + 1 = n :=
    hWW'.2
  omega

/-- A restriction-table output on the left intersection evaluates to the
original ambient function on every common `k`-subspace. -/
theorem leftRestriction_realizes_common
    (data : LocalClassification (n := n) 𝔽 V f)
    {W W' : Grassmannian 𝔽 V n}
    (leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k)
    (hleft : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
      (data.trivialization W).form leftForm) :
    ∀ X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k,
      TrivialForm.eval (𝔽 := 𝔽)
          (V := leftIntersection 𝔽 V W W') leftForm X =
        f (commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X) := by
  intro X
  let Y := Restriction.includeGrassmannian
    (leftIntersection 𝔽 V W W') X
  have hlocal := hleft X
  have hambient := congrFun (data.trivialization W).realizes Y
  exact hlocal.symm.trans hambient.symm

/-- Both adjacent local presentations, expressed on the same left-hand model
of the common intersection.

`right_realizes` is precisely the remaining transport obligation: construct
the right restriction, move it across the canonical linear equivalence
between the two intersection models, and prove that its evaluation is the
same ambient restriction. -/
structure CommonIntersectionPresentations
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) where
  leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k
  rightForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k
  left_restricts : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
    (data.trivialization W).form leftForm
  right_realizes :
    ∀ X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k,
      TrivialForm.eval (𝔽 := 𝔽)
          (V := leftIntersection 𝔽 V W W') rightForm X =
        f (commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X)
  left_polarity : data.localPolarity W =
    TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') leftForm
  right_polarity : data.localPolarity W' =
    TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') rightForm

/-- Exact transport data still needed for the right-hand restriction.

This record separates the ordinary restriction-table output on the right
from the purely functorial transport across `intersectionLinearEquiv`.  A
generic constructor-by-constructor transport of `TrivialForm` should supply
`transport_eval` and `transport_polarity`; the canonical equivalence should
supply `ambient_compat`. -/
structure RightRestrictionTransport
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) where
  rawRightForm : TrivialForm 𝔽 (rightIntersection 𝔽 V W W') k
  transportedRightForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k
  raw_restricts : RestrictsTo 𝔽 W'.1 (rightIntersection 𝔽 V W W') k
    (data.trivialization W').form rawRightForm
  transport_eval :
    ∀ X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k,
      TrivialForm.eval (𝔽 := 𝔽)
          (V := leftIntersection 𝔽 V W W') transportedRightForm X =
        TrivialForm.eval (𝔽 := 𝔽)
          (V := rightIntersection 𝔽 V W W') rawRightForm
            (transportIntersectionGrassmannian (𝔽 := 𝔽) (V := V) W W' X)
  restriction_polarity : data.localPolarity W' =
    TrivialForm.polarity 𝔽 (rightIntersection 𝔽 V W W') rawRightForm
  transport_polarity :
    TrivialForm.polarity 𝔽 (rightIntersection 𝔽 V W W') rawRightForm =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W')
        transportedRightForm
  ambient_compat :
    ∀ X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k,
      rightCommonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X =
        commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X

namespace RightRestrictionTransport

/-- Transported right evaluation is the original ambient restriction. -/
theorem realizes_common
    {data : LocalClassification (n := n) 𝔽 V f}
    (T : RightRestrictionTransport (k := k) (𝔽 := 𝔽) (V := V) data W W') :
    ∀ X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k,
      TrivialForm.eval (𝔽 := 𝔽)
          (V := leftIntersection 𝔽 V W W') T.transportedRightForm X =
        f (commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X) := by
  intro X
  let Y := transportIntersectionGrassmannian (𝔽 := 𝔽) (V := V) W W' X
  let Z := Restriction.includeGrassmannian
    (rightIntersection 𝔽 V W W') Y
  have htransport := T.transport_eval X
  have hrestrict := T.raw_restricts Y
  have hambient : Restriction.restrict W'.1 f Z =
      TrivialForm.eval (𝔽 := 𝔽) (V := W'.1)
        (data.trivialization W').form Z :=
    congrFun (data.trivialization W').realizes Z
  calc
    TrivialForm.eval (𝔽 := 𝔽)
        (V := leftIntersection 𝔽 V W W') T.transportedRightForm X =
        TrivialForm.eval (𝔽 := 𝔽)
          (V := rightIntersection 𝔽 V W W') T.rawRightForm Y := by
      simpa [Y] using htransport
    _ = TrivialForm.eval (𝔽 := 𝔽) (V := W'.1)
          (data.trivialization W').form Z := by
      simpa [Z] using hrestrict.symm
    _ = f (rightCommonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X) := by
      simpa [Z, Y, rightCommonAmbientGrassmannian, Restriction.restrict]
        using hambient.symm
    _ = f (commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X) :=
      congrArg f (T.ambient_compat X)

theorem polarity
    {data : LocalClassification (n := n) 𝔽 V f}
    (T : RightRestrictionTransport (k := k) (𝔽 := 𝔽) (V := V) data W W') :
    data.localPolarity W' = TrivialForm.polarity 𝔽
      (leftIntersection 𝔽 V W W') T.transportedRightForm :=
  T.restriction_polarity.trans T.transport_polarity

end RightRestrictionTransport

/-- Left restriction-table output plus exact right transport data construct
the common presentations consumed by the edge theorem. -/
def CommonIntersectionPresentations.ofRightTransport
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n)
    (leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k)
    (hleft : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
      (data.trivialization W).form leftForm)
    (hleftPolarity : data.localPolarity W =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') leftForm)
    (right : RightRestrictionTransport (𝔽 := 𝔽) (V := V) data W W') :
    CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W' where
  leftForm := leftForm
  rightForm := right.transportedRightForm
  left_restricts := hleft
  right_realizes := right.realizes_common
  left_polarity := hleftPolarity
  right_polarity := right.polarity

namespace CommonIntersectionPresentations

/-- The two transported forms present the same function on the common
intersection. -/
theorem evaluationsEqual
    (P : CommonIntersectionPresentations (k := k) (𝔽 := 𝔽) (V := V)
      data W W') :
    TrivialForm.EvaluationsEqual 𝔽 (leftIntersection 𝔽 V W W')
      P.leftForm P.rightForm := by
  intro X
  exact (leftRestriction_realizes_common data P.leftForm P.left_restricts X).trans
    (P.right_realizes X).symm

end CommonIntersectionPresentations

/-- Common-intersection presentations on every adjacent pair imply the edge
polarity invariant.  The numerical hypothesis `k + 3 ≤ n` is exactly what
polarity uniqueness needs on the `(n-1)`-dimensional intersection. -/
theorem edgePolarityInvariant_of_commonIntersectionPresentations
    [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 3 ≤ n)
    (hpresent : ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
      GrassmannGraph.Adjacent 𝔽 V W W' →
        CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W') :
    data.EdgePolarityInvariant := by
  intro W W' hWW'
  let P := hpresent hWW'
  have hdim := finrank_leftIntersection_of_adjacent
    (𝔽 := 𝔽) (V := V) hWW'
  have hunique : TrivialForm.PolarityUnique 𝔽
      (leftIntersection 𝔽 V W W') k :=
    TrivialForm.polarityUnique_of_dimensionBounds 𝔽
      (leftIntersection 𝔽 V W W') h2k (by omega)
  exact edgePolarity_eq_of_common_presentations data hWW'
    P.leftForm P.rightForm hunique P.evaluationsEqual
    P.left_polarity P.right_polarity

/-- Consequently the chosen local trivializations have one polarity on every
`n`-container. -/
theorem exists_uniformPolarity_of_commonIntersectionPresentations
    [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 3 ≤ n)
    (hnV : n ≤ Module.finrank 𝔽 V)
    (hpresent : ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
      GrassmannGraph.Adjacent 𝔽 V W W' →
        CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W') :
    ∃ s : RestrictionPolarity, ∀ W : Grassmannian 𝔽 V n,
      data.localPolarity W = s :=
  data.exists_uniformPolarity
    (edgePolarityInvariant_of_commonIntersectionPresentations
      data h2k hkn hpresent) hnV

end RestrictionTable

end GrassmannDegreeOne
