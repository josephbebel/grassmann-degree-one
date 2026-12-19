import GrassmannDegreeOne.CoordinateRestrictionReconstruction

/-!
# Decomposing ambient marker gluing

Canonical local markers take values in each container, whereas the fixed-point
and nonvanishing propagation theorems are phrased for one ambient point or
covector.  This module isolates the two required lift-and-propagate laws and
proves the markerless case unconditionally.  Thus the full ambient gluing law
is reduced to one point-bearing and one covector-bearing statement.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uM

variable (K : Type*) [Field K]

/-- A coherent local classification is reconstructed by one ambient trivial
form on every container. -/
def HasAmbientReconstruction
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f) : Prop :=
  ∃ t : TrivialForm K M k, ∀ W : Grassmannian K M n,
    Restriction.restrict W.1
        (TrivialForm.eval (𝔽 := K) (V := M) t) =
      TrivialForm.eval (𝔽 := K) (V := W.1)
        (data.trivialization W).form

/-- A positive local form carrying neither kind of marker is `0`. -/
theorem eq_zero_of_canonicalMarkers_none
    {M : Type*} [AddCommGroup M] [Module K M] {k : ℕ}
    (t : TrivialForm K M k)
    (hp : TrivialForm.canonicalPointMarker K M t = none)
    (hr : TrivialForm.canonicalCovectorMarker K M t = none)
    (hpol : TrivialForm.polarity K M t = .positive) :
    t = .zero := by
  cases t <;>
    simp_all [TrivialForm.canonicalPointMarker,
      TrivialForm.canonicalCovectorMarker, TrivialForm.polarity]

/-- A negative local form carrying neither kind of marker is `1`. -/
theorem eq_one_of_canonicalMarkers_none
    {M : Type*} [AddCommGroup M] [Module K M] {k : ℕ}
    (t : TrivialForm K M k)
    (hp : TrivialForm.canonicalPointMarker K M t = none)
    (hr : TrivialForm.canonicalCovectorMarker K M t = none)
    (hpol : TrivialForm.polarity K M t = .negative) :
    t = .one := by
  cases t <;>
    simp_all [TrivialForm.canonicalPointMarker,
      TrivialForm.canonicalCovectorMarker, TrivialForm.polarity]

/-- If every local form is markerless, uniform polarity reconstructs the
ambient constant form without any gluing assumption. -/
theorem hasAmbientReconstruction_of_markers_none
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (huniform : ∃ s : RestrictionPolarity,
      ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s)
    (hpnone : ∀ W, data.pointMarker W = none)
    (hrnone : ∀ W, data.covectorMarker W = none) :
    HasAmbientReconstruction K data := by
  obtain ⟨s, hs⟩ := huniform
  cases s with
  | positive =>
      refine ⟨.zero, fun W => ?_⟩
      have hpol := hs W
      change TrivialForm.polarity K W.1
        (data.trivialization W).form = .positive at hpol
      have hform := eq_zero_of_canonicalMarkers_none K
        (data.trivialization W).form (hpnone W) (hrnone W) hpol
      rw [hform]
      funext X
      rfl
  | negative =>
      refine ⟨.one, fun W => ?_⟩
      have hpol := hs W
      change TrivialForm.polarity K W.1
        (data.trivialization W).form = .negative at hpol
      have hform := eq_one_of_canonicalMarkers_none K
        (data.trivialization W).form (hpnone W) (hrnone W) hpol
      rw [hform]
      funext X
      rfl

/-- All graph connectivity needed for point and covector marker propagation
is automatic in the Step 3 range. -/
theorem markerPropagationGraphs_available
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {n : ℕ} (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M) :
    GrassmannGraph.FixedPointGraphsPreconnected K M n ∧
      ∀ r : Covector K M,
        (GrassmannGraph.nonvanishingGraph K M (k := n) r).Preconnected := by
  have hfixed : GrassmannGraph.FixedPointGraphsPreconnected K M n := by
    apply GrassmannGraph.fixedPointGraphsPreconnected_of_quotient K M
      (GrassmannGraph.hasFixedPointQuotientIso_finiteDimensional K M
        (by omega))
    intro p
    apply GrassmannGraph.graph_preconnected_finiteDimensional K (n - 1)
      (M ⧸ p.submodule)
    have hdim := p.submodule.finrank_quotient_add_finrank
    rw [p.finrank_submodule] at hdim
    omega
  have hext : GrassmannGraph.HasPairPointExtension K M n :=
    GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension K M
      (GrassmannGraph.hasSubspaceExtension_finiteDimensional K M) h2n hnM
  exact ⟨hfixed, fun r =>
    GrassmannGraph.nonvanishingGraph_preconnected_of_fixedPoint K M
      hfixed hext r⟩

/-- A nonempty canonical local point marker always has a canonical ambient
lift, and the marker is realized by the chosen local constructor. -/
theorem exists_ambientPoint_of_pointMarker_ne_none
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (W : Grassmannian K M n) (hmarker : data.pointMarker W ≠ none) :
    ∃ (sign : PointMarkerSign) (q : Point K W.1) (p : Point K M),
      data.pointMarker W = some (sign, q) ∧
      p = Restriction.includePoint W.1 q ∧
      TrivialForm.PointMarkerRealized K W.1
        (data.trivialization W).form (sign, q) := by
  cases hm : data.pointMarker W with
  | none => exact False.elim (hmarker hm)
  | some marker =>
      rcases marker with ⟨sign, q⟩
      refine ⟨sign, q, Restriction.includePoint W.1 q, rfl, rfl, ?_⟩
      exact data.pointMarker_realizes W (sign, q) hm

/-- A nonempty canonical local covector marker is realized by the chosen
local constructor. -/
theorem exists_realizedCovector_of_covectorMarker_ne_none
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (W : Grassmannian K M n) (hmarker : data.covectorMarker W ≠ none) :
    ∃ r : Covector K W.1,
      data.covectorMarker W = some r ∧
      TrivialForm.CovectorMarkerRealized K W.1
        (data.trivialization W).form r := by
  cases hm : data.covectorMarker W with
  | none => exact False.elim (hmarker hm)
  | some r =>
      exact ⟨r, rfl, data.covectorMarker_realizes W r hm⟩

/-- Every local functional extends to the ambient space.  Nonzeroness of the
local projective representative forces the chosen ambient extension to be
nonzero as well. -/
theorem exists_ambientFunctional_extending_covector
    {M : Type*} [AddCommGroup M] [Module K M]
    (W : Submodule K M) (s : Covector K W) :
    ∃ φ : Module.Dual K M,
      φ ≠ 0 ∧ W.subtype.dualMap φ = s.rep := by
  obtain ⟨φ, hφ⟩ :=
    LinearMap.dualMap_surjective_of_injective W.injective_subtype s.rep
  refine ⟨φ, ?_, hφ⟩
  intro hzero
  apply s.rep_nonzero
  rw [← hφ, hzero]
  exact LinearMap.map_zero _

/-- A fixed ambient point matches an intrinsic local point marker when the
local marker is its canonical contained representative with the same sign. -/
def CanonicalPointMarkerMatches
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (p : Point K M) (sign : PointMarkerSign)
    (W : GrassmannGraph.fixedPointSet K M (k := n) p) : Prop :=
  data.pointMarker W.1 = some
    (sign, RestrictionTable.containedPoint K M W.1.1 p W.2)

/-- A local point marker matches the ambient point obtained by inclusion. -/
theorem canonicalPointMarkerMatches_includePoint
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (W : Grassmannian K M n) (sign : PointMarkerSign) (q : Point K W.1)
    (hmarker : data.pointMarker W = some (sign, q)) :
    CanonicalPointMarkerMatches K data
      (Restriction.includePoint W.1 q) sign
      ⟨W, Restriction.includePoint_mem W.1 q⟩ := by
  change data.pointMarker W = some
    (sign, RestrictionTable.containedPoint K M W.1
      (Restriction.includePoint W.1 q) (Restriction.includePoint_mem W.1 q))
  rw [show RestrictionTable.containedPoint K M W.1
      (Restriction.includePoint W.1 q) (Restriction.includePoint_mem W.1 q) = q by
    exact (Restriction.pointEquivContained W.1).symm_apply_apply q]
  exact hmarker

/-- Nonvanishing of an ambient covector on a container makes its restricted
representative nonzero. -/
private theorem dualMap_ne_zero_of_mem_nonvanishing
    {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (r : Covector K M)
    (W : GrassmannGraph.nonvanishingSet K M (k := n) r) :
    W.1.1.subtype.dualMap r.rep ≠ 0 := by
  intro hzero
  rcases W.2 with ⟨p, hpW, hpr⟩
  apply hpr
  exact hpW.trans (by
    intro x hx
    rw [Projectivization.submodule_eq,
      RestrictionTable.mem_span_dualCoannihilator_iff]
    have happ := LinearMap.congr_fun hzero ⟨x, hx⟩
    simpa [LinearMap.dualMap_apply] using happ)

/-- The canonical local restriction of a fixed ambient covector on a
nonvanishing container. -/
noncomputable def ambientCovectorMarkerAt
    {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (r : Covector K M)
    (W : GrassmannGraph.nonvanishingSet K M (k := n) r) :
    Covector K W.1.1 :=
  RestrictionTable.restrictedCovector K M W.1.1 r
    (dualMap_ne_zero_of_mem_nonvanishing K r W)

/-- A local projective covector extends to an ambient projective covector
whose canonical restriction on the seed container is exactly the original
covector. -/
theorem exists_ambientCovector_matching_local
    {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (W : Grassmannian K M n) (s : Covector K W.1) :
    ∃ (r : Covector K M)
      (hW : W ∈ GrassmannGraph.nonvanishingSet K M (k := n) r),
      ambientCovectorMarkerAt K r ⟨W, hW⟩ = s := by
  obtain ⟨φ, hφne, hφ⟩ :=
    exists_ambientFunctional_extending_covector K W.1 s
  let r : Covector K M := Projectivization.mk K φ hφne
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K φ hφne
  have ha' : (a : K) • φ = r.rep := by
    simpa only [r, Units.smul_def] using ha
  have hrestrict : W.1.subtype.dualMap r.rep = (a : K) • s.rep := by
    calc
      W.1.subtype.dualMap r.rep =
          W.1.subtype.dualMap ((a : K) • φ) := by rw [ha']
      _ = (a : K) • W.1.subtype.dualMap φ := by rw [LinearMap.map_smul]
      _ = (a : K) • s.rep := by rw [hφ]
  have hrestrict_ne : W.1.subtype.dualMap r.rep ≠ 0 := by
    intro hzero
    have hazero : (a : K) • s.rep = 0 := hrestrict.symm.trans hzero
    exact s.rep_nonzero ((smul_eq_zero.mp hazero).resolve_left a.ne_zero)
  obtain ⟨x, hx⟩ : ∃ x : W.1, W.1.subtype.dualMap r.rep x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hrestrict_ne
    ext x
    exact hall x
  have hx0 : x ≠ 0 := by
    intro hzero
    subst x
    exact hx (LinearMap.map_zero _)
  let p : Point K M :=
    Projectivization.mk K (x : M) (Subtype.coe_injective.ne hx0)
  have hpW : memSubspace K M p W.1 := by
    rw [memSubspace]
    change Submodule.span K {(x : M)} ≤ W.1
    rw [Submodule.span_singleton_le_iff_mem]
    exact x.2
  have hpr : ¬Incident K M p r := by
    intro hincident
    have hxmem : (x : M) ∈ r.submodule.dualCoannihilator := by
      apply hincident
      change (x : M) ∈ Submodule.span K {(x : M)}
      exact Submodule.mem_span_singleton_self (R := K) (x : M)
    rw [Projectivization.submodule_eq,
      RestrictionTable.mem_span_dualCoannihilator_iff] at hxmem
    exact hx (by simpa [LinearMap.dualMap_apply] using hxmem)
  have hW : W ∈ GrassmannGraph.nonvanishingSet K M (k := n) r :=
    ⟨p, hpW, hpr⟩
  refine ⟨r, hW, ?_⟩
  unfold ambientCovectorMarkerAt RestrictionTable.restrictedCovector
  rw [← s.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  exact ⟨(a : K), hrestrict.symm⟩

/-- A fixed ambient covector matches an intrinsic local covector marker when
the latter is its canonical projective restriction. -/
def CanonicalCovectorMarkerMatches
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (r : Covector K M)
    (W : GrassmannGraph.nonvanishingSet K M (k := n) r) : Prop :=
  data.covectorMarker W.1 = some (ambientCovectorMarkerAt K r W)

/-- Any realized local covector marker supplies an ambient matching seed for
nonvanishing-graph propagation. -/
theorem exists_ambientCovectorSeed_of_localMarker
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (W : Grassmannian K M n) (s : Covector K W.1)
    (hmarker : data.covectorMarker W = some s) :
    ∃ (r : Covector K M)
      (hW : W ∈ GrassmannGraph.nonvanishingSet K M (k := n) r),
      CanonicalCovectorMarkerMatches K data r ⟨W, hW⟩ := by
  obtain ⟨r, hW, hrs⟩ := exists_ambientCovector_matching_local K W s
  refine ⟨r, hW, ?_⟩
  unfold CanonicalCovectorMarkerMatches
  rw [hrs]
  exact hmarker

/-- Same-polarity presentations of the same function have the same intrinsic
markers once there is one spare dimension.  This is the exact uniqueness
statement not supplied by `TrivialForm.PolarityUnique`: the latter remembers
only the two-element polarity, whereas marker propagation must remember the
point or covector carried by a constructor. -/
def SamePolarityCanonicalMarkerUnique (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k : ℕ}, 2 ≤ k → k + 1 ≤ Module.finrank K M →
      ∀ (t s : TrivialForm K M k),
        TrivialForm.EvaluationsEqual K M t s →
        TrivialForm.polarity K M t = TrivialForm.polarity K M s →
        (∀ m, TrivialForm.canonicalPointMarker K M t = some m ↔
          TrivialForm.canonicalPointMarker K M s = some m) ∧
        (∀ r, TrivialForm.canonicalCovectorMarker K M t = some r ↔
          TrivialForm.canonicalCovectorMarker K M s = some r)

/-- Pullback along a linear equivalence transports the intrinsic point marker
constructor-by-constructor. -/
theorem canonicalPointMarker_pullTrivialForm
    {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k : ℕ} (e : M ≃ₗ[K] N) (t : TrivialForm K N k) :
    TrivialForm.canonicalPointMarker K M
        (RestrictionTable.pullTrivialForm e t) =
      (TrivialForm.canonicalPointMarker K N t).map
        (fun m => (m.1, RestrictionTable.pullPoint e m.2)) := by
  cases t <;> rfl

/-- Pullback along a linear equivalence transports the intrinsic covector
marker constructor-by-constructor. -/
theorem canonicalCovectorMarker_pullTrivialForm
    {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k : ℕ} (e : M ≃ₗ[K] N) (t : TrivialForm K N k) :
    TrivialForm.canonicalCovectorMarker K M
        (RestrictionTable.pullTrivialForm e t) =
      (TrivialForm.canonicalCovectorMarker K N t).map
        (RestrictionTable.pullCovector e) := by
  cases t <;> rfl

/-- The exact adjacent-edge row required to propagate an ambient point
through intrinsic canonical local markers.  The numerical and polarity
hypotheses are essential: without them arbitrary chosen local
trivializations can represent the same function with different markers. -/
def CanonicalPointMarkerEdgeLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f)
      (_h2k : 2 ≤ k) (_hkn : k + 2 ≤ n)
      (_huniform : ∃ s : RestrictionPolarity,
        ∀ W : Grassmannian K M n,
          data.toLocalClassification.localPolarity W = s)
      (p : Point K M) (sign : PointMarkerSign),
      ∀ ⦃W W' : GrassmannGraph.fixedPointSet K M (k := n) p⦄,
        (GrassmannGraph.fixedPointGraph K M (k := n) p).Adj W W' →
          (CanonicalPointMarkerMatches K data p sign W ↔
            CanonicalPointMarkerMatches K data p sign W')

/-- The exact adjacent-edge row required to propagate an ambient covector
through intrinsic canonical local markers in the same dimension and
uniform-polarity range. -/
def CanonicalCovectorMarkerEdgeLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f)
      (_h2k : 2 ≤ k) (_hkn : k + 2 ≤ n)
      (_huniform : ∃ s : RestrictionPolarity,
        ∀ W : Grassmannian K M n,
          data.toLocalClassification.localPolarity W = s)
      (r : Covector K M),
      ∀ ⦃W W' : GrassmannGraph.nonvanishingSet K M (k := n) r⦄,
        (GrassmannGraph.nonvanishingGraph K M (k := n) r).Adj W W' →
          (CanonicalCovectorMarkerMatches K data r W ↔
            CanonicalCovectorMarkerMatches K data r W')

/-- Fixed-point connectivity propagates a matching canonical point marker
from one seed container to every container containing that point. -/
theorem canonicalPointMarker_propagates
    {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (huniform : ∃ s : RestrictionPolarity,
      ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s)
    (hfixed : GrassmannGraph.FixedPointGraphsPreconnected K M n)
    (hedge : CanonicalPointMarkerEdgeLaw K M)
    (p : Point K M) (sign : PointMarkerSign)
    (W₀ : GrassmannGraph.fixedPointSet K M (k := n) p)
    (hW₀ : CanonicalPointMarkerMatches K data p sign W₀) :
    ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
      CanonicalPointMarkerMatches K data p sign W := by
  intro W
  have heq := GrassmannGraph.localInvariant_constant_on_fixedPoint K M
    hfixed p (fun X => CanonicalPointMarkerMatches K data p sign X)
    (fun ⦃X Y⦄ h =>
      propext (hedge M data h2k hkn huniform p sign h)) W₀ W
  exact Eq.mp heq hW₀

/-- Nonvanishing-graph connectivity propagates a matching canonical covector
marker from one seed container to every container on which it is nonzero. -/
theorem canonicalCovectorMarker_propagates
    {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (huniform : ∃ s : RestrictionPolarity,
      ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s)
    (r : Covector K M)
    (hconn :
      (GrassmannGraph.nonvanishingGraph K M (k := n) r).Preconnected)
    (hedge : CanonicalCovectorMarkerEdgeLaw K M)
    (W₀ : GrassmannGraph.nonvanishingSet K M (k := n) r)
    (hW₀ : CanonicalCovectorMarkerMatches K data r W₀) :
    ∀ W : GrassmannGraph.nonvanishingSet K M (k := n) r,
      CanonicalCovectorMarkerMatches K data r W := by
  intro W
  have heq := GrassmannGraph.localInvariant_constant_on_nonvanishing K M
    hconn (fun X => CanonicalCovectorMarkerMatches K data r X)
    (fun ⦃X Y⦄ h =>
      propext (hedge M data h2k hkn huniform r h)) W₀ W
  exact Eq.mp heq hW₀

/-- The point-bearing lift-and-propagate law required by ambient gluing. -/
def PointBearingMarkerGluingLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      (∃ W : Grassmannian K M n, data.pointMarker W ≠ none) →
      HasAmbientReconstruction K data

/-- The covector-bearing lift-and-propagate law required after ruling out
point markers. -/
def CovectorBearingMarkerGluingLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      (∀ W : Grassmannian K M n, data.pointMarker W = none) →
      (∃ W : Grassmannian K M n, data.covectorMarker W ≠ none) →
      HasAmbientReconstruction K data

/-- Once a single ambient point and sign match every containing container,
the remaining task is constructor identification on containers not containing
the point and, in the mixed case, covector reconstruction. -/
def PropagatedPointReconstructionLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      (∃ (p : Point K M) (sign : PointMarkerSign),
        ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
          CanonicalPointMarkerMatches K data p sign W) →
      HasAmbientReconstruction K data

/-- Once an ambient covector matches every nonvanishing container, the
remaining task is constructor identification on vanishing containers and the
possible mixed point term. -/
def PropagatedCovectorReconstructionLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      (∀ W : Grassmannian K M n, data.pointMarker W = none) →
      (∃ r : Covector K M,
        ∀ W : GrassmannGraph.nonvanishingSet K M (k := n) r,
          CanonicalCovectorMarkerMatches K data r W) →
      HasAmbientReconstruction K data

/-- The point adjacent-edge row and post-propagation constructor
identification imply point-bearing marker gluing. -/
theorem pointBearingMarkerGluingLaw_of_edge_and_reconstruction
    (universeWitness : Type uM)
    (hedge : CanonicalPointMarkerEdgeLaw K universeWitness)
    (hreconstruct : PropagatedPointReconstructionLaw K universeWitness) :
    PointBearingMarkerGluingLaw K universeWitness := by
  classical
  intro M _ _ _ k n f data h2k hkn hnM huniform hseed
  obtain ⟨W₀, hW₀⟩ := hseed
  cases hm : data.pointMarker W₀ with
  | none => exact False.elim (hW₀ hm)
  | some marker =>
      rcases marker with ⟨sign, q⟩
      let p := Restriction.includePoint W₀.1 q
      let Wseed : GrassmannGraph.fixedPointSet K M (k := n) p :=
        ⟨W₀, Restriction.includePoint_mem W₀.1 q⟩
      have hmatch : CanonicalPointMarkerMatches K data p sign Wseed := by
        exact canonicalPointMarkerMatches_includePoint K data W₀ sign q hm
      have hgraphs := markerPropagationGraphs_available K (M := M)
        (n := n) (by omega) hnM
      have hall := canonicalPointMarker_propagates K data h2k hkn huniform
        hgraphs.1 hedge p sign Wseed hmatch
      exact hreconstruct M data h2k hkn hnM huniform ⟨p, sign, hall⟩

/-- The covector adjacent-edge row and post-propagation constructor
identification imply covector-bearing marker gluing. -/
theorem covectorBearingMarkerGluingLaw_of_edge_and_reconstruction
    (universeWitness : Type uM)
    (hedge : CanonicalCovectorMarkerEdgeLaw K universeWitness)
    (hreconstruct : PropagatedCovectorReconstructionLaw K universeWitness) :
    CovectorBearingMarkerGluingLaw K universeWitness := by
  classical
  intro M _ _ _ k n f data h2k hkn hnM huniform hpnone hseed
  obtain ⟨W₀, hW₀⟩ := hseed
  cases hm : data.covectorMarker W₀ with
  | none => exact False.elim (hW₀ hm)
  | some s =>
      obtain ⟨r, hseedNonvanishing, hmatch⟩ :=
        exists_ambientCovectorSeed_of_localMarker K data W₀ s hm
      let Wseed : GrassmannGraph.nonvanishingSet K M (k := n) r :=
        ⟨W₀, hseedNonvanishing⟩
      have hgraphs := markerPropagationGraphs_available K (M := M)
        (n := n) (by omega) hnM
      have hall := canonicalCovectorMarker_propagates K data h2k hkn
        huniform r (hgraphs.2 r) hedge Wseed hmatch
      exact hreconstruct M data h2k hkn hnM huniform hpnone ⟨r, hall⟩

/-- The two nonconstant marker laws, together with the unconditional
markerless case, imply the full ambient marker-gluing law used by coordinate
restriction Step 3. -/
theorem ambientMarkerGluingLaw_of_point_and_covector
    (universeWitness : Type uM)
    (hpoint : PointBearingMarkerGluingLaw K universeWitness)
    (hcovector : CovectorBearingMarkerGluingLaw K universeWitness) :
    AmbientMarkerGluingLaw K universeWitness := by
  classical
  unfold AmbientMarkerGluingLaw
  intro M _ _ _ k n f data h2k hkn hnM huniform
  by_cases hpnone : ∀ W : Grassmannian K M n, data.pointMarker W = none
  · by_cases hrnone : ∀ W : Grassmannian K M n,
        data.covectorMarker W = none
    · exact hasAmbientReconstruction_of_markers_none K data
        huniform hpnone hrnone
    · apply hcovector M data h2k hkn hnM huniform hpnone
      push Not at hrnone
      exact hrnone
  · apply hpoint M data h2k hkn hnM huniform
    push Not at hpnone
    exact hpnone

end GrassmannDegreeOne
