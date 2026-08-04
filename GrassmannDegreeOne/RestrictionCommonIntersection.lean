import GrassmannDegreeOne.TrivialFormUniqueness
import GrassmannDegreeOne.GrassmannDuality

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

section LinearEquivTransport

variable {M N : Type*}
variable [AddCommGroup M] [Module 𝔽 M]
variable [AddCommGroup N] [Module 𝔽 N]

/-- A linear equivalence transports fixed-dimensional subspaces without
changing their dimension. -/
def linearEquivGrassmannian (e : M ≃ₗ[𝔽] N)
    (X : Grassmannian 𝔽 M k) : Grassmannian 𝔽 N k :=
  ⟨X.1.map (e : M →ₗ[𝔽] N),
    (LinearEquiv.finrank_map_eq e X.1).trans X.2⟩

/-- Pull a projective point back along a linear equivalence. -/
noncomputable def pullPoint (e : M ≃ₗ[𝔽] N) (p : Point 𝔽 N) : Point 𝔽 M :=
  Projectivization.map (e.symm : N →ₗ[𝔽] M) e.symm.injective p

/-- Pull a projective covector back along a linear equivalence. -/
noncomputable def pullCovector (e : M ≃ₗ[𝔽] N)
    (r : Covector 𝔽 N) : Covector 𝔽 M :=
  Projectivization.map (e.dualMap : Module.Dual 𝔽 N →ₗ[𝔽]
    Module.Dual 𝔽 M) e.dualMap.injective r

theorem memSubspace_pullPoint_iff (e : M ≃ₗ[𝔽] N) (p : Point 𝔽 N)
    (X : Grassmannian 𝔽 M k) :
    memSubspace 𝔽 M (pullPoint e p) X.1 ↔
      memSubspace 𝔽 N p (linearEquivGrassmannian e X).1 := by
  induction p using Projectivization.ind with
  | h v hv =>
      rw [pullPoint, Projectivization.map_mk]
      simp only [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem, linearEquivGrassmannian]
      change e.symm v ∈ X.1 ↔
        v ∈ X.1.map (e : M →ₗ[𝔽] N)
      rw [Submodule.mem_map]
      constructor
      · intro hx
        exact ⟨e.symm v, hx, by simp⟩
      · rintro ⟨x, hx, heq⟩
        have : x = e.symm v := by
          apply e.injective
          simpa using heq
        simpa [this] using hx

theorem mem_pullCovector_dualCoannihilator_iff
    (e : M ≃ₗ[𝔽] N) (r : Covector 𝔽 N) (x : M) :
    x ∈ (pullCovector e r).submodule.dualCoannihilator ↔
      e x ∈ r.submodule.dualCoannihilator := by
  induction r using Projectivization.ind with
  | h φ hφ =>
      rw [pullCovector, Projectivization.map_mk]
      simp only [Projectivization.submodule_mk,
        mem_span_dualCoannihilator_iff]
      change (LinearMap.dualMap (e : M →ₗ[𝔽] N) φ) x = 0 ↔
        φ (e x) = 0
      rfl

theorem pointIndicator_pullPoint (e : M ≃ₗ[𝔽] N) (p : Point 𝔽 N)
    (X : Grassmannian 𝔽 M k) :
    pointIndicator 𝔽 M (pullPoint e p) X =
      pointIndicator 𝔽 N p (linearEquivGrassmannian e X) := by
  classical
  simp only [pointIndicator]
  rw [if_congr (memSubspace_pullPoint_iff e p X) rfl rfl]

theorem hyperplaneIndicator_pullCovector
    (e : M ≃ₗ[𝔽] N) (r : Covector 𝔽 N)
    (X : Grassmannian 𝔽 M k) :
    hyperplaneIndicator 𝔽 M (pullCovector e r) X =
      hyperplaneIndicator 𝔽 N r (linearEquivGrassmannian e X) := by
  classical
  simp only [hyperplaneIndicator]
  apply if_congr
  · constructor
    · intro h y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (mem_pullCovector_dualCoannihilator_iff e r x).1 (h hx)
    · intro h x hx
      apply (mem_pullCovector_dualCoannihilator_iff e r x).2
      exact h ⟨x, hx, rfl⟩
  · rfl
  · rfl

theorem incident_pull_iff (e : M ≃ₗ[𝔽] N)
    (p : Point 𝔽 N) (r : Covector 𝔽 N) :
    Incident 𝔽 M (pullPoint e p) (pullCovector e r) ↔
      Incident 𝔽 N p r := by
  induction p using Projectivization.ind with
  | h v hv =>
      induction r using Projectivization.ind with
      | h φ hφ =>
          rw [pullPoint, pullCovector, Projectivization.map_mk,
            Projectivization.map_mk]
          simp only [Incident, Projectivization.submodule_mk,
            Submodule.span_le, Set.singleton_subset_iff,
            SetLike.mem_coe]
          rw [mem_span_dualCoannihilator_iff,
            mem_span_dualCoannihilator_iff]
          simp

/-- Pull a trivial form back along a linear equivalence. -/
noncomputable def pullTrivialForm (e : M ≃ₗ[𝔽] N) :
    TrivialForm 𝔽 N k → TrivialForm 𝔽 M k
  | .zero => .zero
  | .one => .one
  | .point p => .point (pullPoint e p)
  | .pointComplement p => .pointComplement (pullPoint e p)
  | .hyperplane r => .hyperplane (pullCovector e r)
  | .hyperplaneComplement r => .hyperplaneComplement (pullCovector e r)
  | .pointHyperplane p r h =>
      .pointHyperplane (pullPoint e p) (pullCovector e r)
        (fun h' => h ((incident_pull_iff e p r).1 h'))
  | .pointHyperplaneComplement p r h =>
      .pointHyperplaneComplement (pullPoint e p) (pullCovector e r)
        (fun h' => h ((incident_pull_iff e p r).1 h'))

theorem eval_pullTrivialForm (e : M ≃ₗ[𝔽] N)
    (t : TrivialForm 𝔽 N k) (X : Grassmannian 𝔽 M k) :
    TrivialForm.eval (𝔽 := 𝔽) (V := M) (pullTrivialForm e t) X =
      TrivialForm.eval (𝔽 := 𝔽) (V := N) t
        (linearEquivGrassmannian e X) := by
  cases t <;>
    simp only [pullTrivialForm, TrivialForm.eval,
      pointIndicator_pullPoint, hyperplaneIndicator_pullCovector]

theorem polarity_pullTrivialForm (e : M ≃ₗ[𝔽] N)
    (t : TrivialForm 𝔽 N k) :
    TrivialForm.polarity 𝔽 M (pullTrivialForm e t) =
      TrivialForm.polarity 𝔽 N t := by
  cases t <;> rfl

end LinearEquivTransport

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
  linearEquivGrassmannian
    (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W') X

/-- Include the transported right-model subspace back into the ambient
space.  The equality with `commonAmbientGrassmannian` is isolated in
`RightRestrictionTransport.ambient_compat` below. -/
def rightCommonAmbientGrassmannian (W W' : Grassmannian 𝔽 V n)
    (X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k) :
    Grassmannian 𝔽 V k :=
  Restriction.includeGrassmannian W'.1
    (Restriction.includeGrassmannian (rightIntersection 𝔽 V W W')
      (transportIntersectionGrassmannian (𝔽 := 𝔽) (V := V) W W' X))

/-- Both routes from the left intersection model back to the ambient space
send a vector to the same underlying vector. -/
theorem rightCommonAmbientGrassmannian_eq
    (W W' : Grassmannian 𝔽 V n)
    (X : Grassmannian 𝔽 (leftIntersection 𝔽 V W W') k) :
    rightCommonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X =
      commonAmbientGrassmannian (𝔽 := 𝔽) (V := V) W W' X := by
  apply Subtype.ext
  ext v
  simp only [rightCommonAmbientGrassmannian, commonAmbientGrassmannian,
    Restriction.includeGrassmannian, transportIntersectionGrassmannian,
    linearEquivGrassmannian, Submodule.mem_map]
  constructor
  · rintro ⟨a, ⟨b, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    let y := intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W' x
    exact ⟨y.1, ⟨y, ⟨x, hx, by simp [y]⟩, rfl⟩, rfl⟩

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

/-- The generic pullback of a right-hand restriction supplies all transport
fields automatically.  Only the ordinary restriction-table output and its
polarity comparison remain as inputs. -/
noncomputable def RightRestrictionTransport.ofRestriction
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n)
    (rightForm : TrivialForm 𝔽 (rightIntersection 𝔽 V W W') k)
    (hright : RestrictsTo 𝔽 W'.1 (rightIntersection 𝔽 V W W') k
      (data.trivialization W').form rightForm)
    (hrightPolarity : data.localPolarity W' =
      TrivialForm.polarity 𝔽 (rightIntersection 𝔽 V W W') rightForm) :
    RightRestrictionTransport (𝔽 := 𝔽) (V := V) data W W' where
  rawRightForm := rightForm
  transportedRightForm := pullTrivialForm
    (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W') rightForm
  raw_restricts := hright
  transport_eval := by
    intro X
    exact eval_pullTrivialForm
      (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W') rightForm X
  restriction_polarity := hrightPolarity
  transport_polarity :=
    (polarity_pullTrivialForm
      (intersectionLinearEquiv (𝔽 := 𝔽) (V := V) W W') rightForm).symm
  ambient_compat := rightCommonAmbientGrassmannian_eq W W'

namespace RightRestrictionTransport

/-- Transported right evaluation is the original ambient restriction. -/
theorem realizes_common
    {data : LocalClassification (n := n) 𝔽 V f}
    {W W' : Grassmannian 𝔽 V n}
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
    {W W' : Grassmannian 𝔽 V n}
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

/-- Ordinary left and right restriction-table outputs, together with their
polarity comparisons, now give common-intersection presentations directly. -/
noncomputable def CommonIntersectionPresentations.ofRestrictions
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n)
    (leftForm : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k)
    (rightForm : TrivialForm 𝔽 (rightIntersection 𝔽 V W W') k)
    (hleft : RestrictsTo 𝔽 W.1 (leftIntersection 𝔽 V W W') k
      (data.trivialization W).form leftForm)
    (hright : RestrictsTo 𝔽 W'.1 (rightIntersection 𝔽 V W W') k
      (data.trivialization W').form rightForm)
    (hleftPolarity : data.localPolarity W =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') leftForm)
    (hrightPolarity : data.localPolarity W' =
      TrivialForm.polarity 𝔽 (rightIntersection 𝔽 V W W') rightForm) :
    CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W' :=
  CommonIntersectionPresentations.ofRightTransport data W W' leftForm hleft
    hleftPolarity
    (RightRestrictionTransport.ofRestriction data W W' rightForm hright
      hrightPolarity)

/-- A strengthened `AdjacentPolarityComparison` contains all the restriction
and polarity information needed above. -/
noncomputable def CommonIntersectionPresentations.ofComparison
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n)
    (C : AdjacentPolarityComparison 𝔽 V data W W') :
    CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W' :=
  CommonIntersectionPresentations.ofRestrictions data W W'
    C.leftForm C.rightForm C.left_restricts C.right_restricts
    (C.left_eq.trans C.left_form_eq.symm)
    (C.right_eq.trans C.right_form_eq.symm)

/-- The complete restriction table gives common-intersection presentations
for every pair of containers, without marker or coherence assumptions. -/
noncomputable def CommonIntersectionPresentations.ofRestrictionTable
    (data : LocalClassification (n := n) 𝔽 V f)
    (W W' : Grassmannian 𝔽 V n) :
    CommonIntersectionPresentations (𝔽 := 𝔽) (V := V) data W W' :=
  let R := AdjacentRestrictionPresentations.ofRestrictionTable 𝔽 V data W W'
  CommonIntersectionPresentations.ofRestrictions data W W'
    R.leftForm R.rightForm R.left_restricts R.right_restricts
    R.left_polarity R.right_polarity

namespace CommonIntersectionPresentations

/-- The two transported forms present the same function on the common
intersection. -/
theorem evaluationsEqual
    {data : LocalClassification (n := n) 𝔽 V f}
    {W W' : Grassmannian 𝔽 V n}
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

/-- Restriction Step 3 in the stable codimension-two range.  The complete
restriction table supplies the two common presentations unconditionally;
`k + 3 ≤ n` is used only because the adjacent intersection has dimension
`n - 1`, where polarity uniqueness needs codimension at least two. -/
theorem coordinateRestrictionStep3
    [FiniteDimensional 𝔽 V]
    (data : LocalClassification (n := n) 𝔽 V f)
    (h2k : 2 ≤ k) (hkn : k + 3 ≤ n) :
    data.EdgePolarityInvariant :=
  edgePolarityInvariant_of_commonIntersectionPresentations data h2k hkn
    (fun {W W'} _ =>
      CommonIntersectionPresentations.ofRestrictionTable data W W')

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
