import GrassmannDegreeOne.CanonicalPointMarkerEdgeLaw
import GrassmannDegreeOne.FixedPointFunctionalGluing
import GrassmannDegreeOne.FixedPointIntersectionRepresentative
import GrassmannDegreeOne.AdjacentCovectorProjectiveCompatibility

/-! # Reconstruction from a propagated ambient point -/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uM

variable (K : Type*) [Field K]

/-- Normalize a linear functional to take value one on `x`. -/
noncomputable def normalizeFunctionalAt
    {E : Type*} [AddCommGroup E] [Module K E]
    (x : E) (r : Module.Dual K E) : Module.Dual K E :=
  (r x)⁻¹ • r

@[simp]
theorem normalizeFunctionalAt_apply
    {E : Type*} [AddCommGroup E] [Module K E]
    (x : E) (r : Module.Dual K E) (y : E) :
    normalizeFunctionalAt K x r y = (r x)⁻¹ * r y := rfl

@[simp]
theorem normalizeFunctionalAt_self
    {E : Type*} [AddCommGroup E] [Module K E]
    (x : E) (r : Module.Dual K E) (hx : r x ≠ 0) :
    normalizeFunctionalAt K x r x = 1 := by
  simp [normalizeFunctionalAt, hx]

/-- Projectively equal nonzero functionals become literally equal after
normalizing them at a vector on which both are nonzero. -/
theorem normalizeFunctionalAt_eq_of_mk_eq_mk
    {E : Type*} [AddCommGroup E] [Module K E]
    (x : E) (r s : Module.Dual K E)
    (hr : r ≠ 0) (hs : s ≠ 0)
    (_hrx : r x ≠ 0) (hsx : s x ≠ 0)
    (hproj : Projectivization.mk K r hr =
      Projectivization.mk K s hs) :
    normalizeFunctionalAt K x r = normalizeFunctionalAt K x s := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' K r s hr hs).mp hproj
  have ha0 : a ≠ 0 := by
    intro hzero
    apply hr
    simpa [hzero] using ha.symm
  apply LinearMap.ext
  intro y
  have hax := LinearMap.congr_fun ha x
  have hay := LinearMap.congr_fun ha y
  have hax' : a * s x = r x := by simpa using hax
  have hay' : a * s y = r y := by simpa using hay
  rw [normalizeFunctionalAt_apply, normalizeFunctionalAt_apply,
    ← hax', ← hay']
  field_simp

/-- Projective equality of the two restricted covectors on a common
intersection gives exact equality of their `p.rep`-normalized values there. -/
theorem normalizedFunctionals_agree_on_fixedPoint_intersection
    {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (p : Point K M)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p)
    (r : Module.Dual K W.1.1) (s : Module.Dual K W'.1.1)
    (hrp : r ⟨p.rep, W.2 (by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self p.rep)⟩ ≠ 0)
    (hsp : s ⟨p.rep, W'.2 (by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self p.rep)⟩ ≠ 0)
    (hproj : Projectivization.mk K
        ((RestrictionTable.leftIntersection K M W.1 W'.1).subtype.dualMap r)
        (fun hzero ↦ hrp (by
          have := LinearMap.congr_fun hzero
            (RestrictionTable.fixedPointLeftIntersectionRep K p W W')
          simpa [LinearMap.dualMap_apply,
            RestrictionTable.fixedPointLeftIntersectionRep] using this)) =
      Projectivization.mk K
        ((RestrictionTable.intersectionLinearEquiv (𝔽 := K) (V := M)
          W.1 W'.1).dualMap
          ((RestrictionTable.rightIntersection K M W.1 W'.1).subtype.dualMap s))
        (fun hzero ↦ hsp (by
          have := LinearMap.congr_fun hzero
            (RestrictionTable.fixedPointLeftIntersectionRep K p W W')
          have hthis :
              s ((RestrictionTable.intersectionLinearEquiv (𝔽 := K) (V := M)
                W.1 W'.1)
                (RestrictionTable.fixedPointLeftIntersectionRep K p W W')) = 0 := by
            simpa [LinearMap.dualMap_apply] using this
          rw [RestrictionTable.intersectionLinearEquiv_fixedPointRep K p W W'] at hthis
          simpa [RestrictionTable.fixedPointRightIntersectionRep] using hthis))) :
      ∀ (x : M) (hxW : x ∈ W.1.1) (hxW' : x ∈ W'.1.1),
      normalizeFunctionalAt K
          ⟨p.rep, W.2 (by
            rw [Projectivization.submodule_eq]
            exact Submodule.mem_span_singleton_self p.rep)⟩ r ⟨x, hxW⟩ =
        normalizeFunctionalAt K
          ⟨p.rep, W'.2 (by
            rw [Projectivization.submodule_eq]
            exact Submodule.mem_span_singleton_self p.rep)⟩ s ⟨x, hxW'⟩ := by
  intro x hxW hxW'
  let φ := (RestrictionTable.leftIntersection K M W.1 W'.1).subtype.dualMap r
  let ψ := (RestrictionTable.intersectionLinearEquiv (𝔽 := K) (V := M)
    W.1 W'.1).dualMap
    ((RestrictionTable.rightIntersection K M W.1 W'.1).subtype.dualMap s)
  let z := RestrictionTable.fixedPointLeftIntersectionRep K p W W'
  have hφz : φ z ≠ 0 := by simpa [φ, z, LinearMap.dualMap_apply,
    RestrictionTable.fixedPointLeftIntersectionRep] using hrp
  have hψz : ψ z ≠ 0 := by
    change s ((RestrictionTable.intersectionLinearEquiv (𝔽 := K) (V := M)
      W.1 W'.1) z) ≠ 0
    rw [RestrictionTable.intersectionLinearEquiv_fixedPointRep K p W W']
    exact hsp
  have hnorm := normalizeFunctionalAt_eq_of_mk_eq_mk K z φ ψ
    (fun h ↦ hφz (by rw [h]; rfl)) (fun h ↦ hψz (by rw [h]; rfl))
    hφz hψz hproj
  have hxI : ⟨x, hxW⟩ ∈
      RestrictionTable.leftIntersection K M W.1 W'.1 := ⟨hxW, hxW'⟩
  have hv := LinearMap.congr_fun hnorm ⟨⟨x, hxW⟩, hxI⟩
  simpa [φ, ψ, z, normalizeFunctionalAt, LinearMap.dualMap_apply,
    RestrictionTable.fixedPointLeftIntersectionRep,
    RestrictionTable.fixedPointRightIntersectionRep,
    RestrictionTable.intersectionLinearEquiv_fixedPointRep,
    RestrictionTable.intersectionLinearEquiv] using hv

/-- Residual mixed-constructor gluing problem after point propagation.  It
only asks for reconstruction on containers containing the propagated point;
the theorem below upgrades this automatically to all containers. -/
def FixedPointPointMarkerConstructorGluingLaw
    (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      ∀ (p : Point K M) (sign : PointMarkerSign),
        (∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
          CanonicalPointMarkerMatches K data p sign W) →
        ∃ t : TrivialForm K M k,
          ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
            Restriction.restrict W.1.1
                (TrivialForm.eval (𝔽 := K) (V := M) t) =
              TrivialForm.eval (𝔽 := K) (V := W.1.1)
                (data.trivialization W.1).form

/-- It is enough to reconstruct the local forms on the containers containing
the propagated point.  Every `k`-subspace can be enlarged, together with the
point, to such an `n`-container. -/
theorem hasAmbientReconstruction_of_fixedPoint_reconstruction
    {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (hkn : k + 1 ≤ n) (hnM : n ≤ Module.finrank K M)
    (p : Point K M) (t : TrivialForm K M k)
    (ht : ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
      Restriction.restrict W.1.1
          (TrivialForm.eval (𝔽 := K) (V := M) t) =
        TrivialForm.eval (𝔽 := K) (V := W.1.1)
          (data.trivialization W.1).form) :
    HasAmbientReconstruction K data := by
  refine ⟨t, fun W ↦ funext fun X ↦ ?_⟩
  let Xₘ : Grassmannian K M k := Restriction.includeGrassmannian W.1 X
  let N : Submodule K M := Xₘ.1 ⊔ p.submodule
  have hNdim : Module.finrank K N ≤ n := by
    calc
      Module.finrank K N ≤
          Module.finrank K Xₘ.1 + Module.finrank K p.submodule :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = k + 1 := by rw [Xₘ.2, p.finrank_submodule]
      _ ≤ n := hkn
  obtain ⟨U, hNU, hUdim⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional K M
      N n hNdim hnM
  let Uₙ : Grassmannian K M n := ⟨U, hUdim⟩
  have hpU : memSubspace K M p U :=
    (show p.submodule ≤ N from le_sup_right).trans hNU
  let Uₚ : GrassmannGraph.fixedPointSet K M (k := n) p := ⟨Uₙ, hpU⟩
  have hXU : Xₘ.1 ≤ U := (show Xₘ.1 ≤ N from le_sup_left).trans hNU
  let Y : Grassmannian K U k :=
    ⟨Xₘ.1.comap U.subtype,
      (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans Xₘ.2⟩
  have hincludeU : Restriction.includeGrassmannian U Y = Xₘ := by
    apply Subtype.ext
    simp [Y, Restriction.includeGrassmannian,
      Submodule.map_comap_subtype, inf_of_le_right hXU]
  have hlocalW := congrFun (data.trivialization W).realizes X
  have hlocalU := congrFun (data.trivialization Uₙ).realizes Y
  have hambU := congrFun (ht Uₚ) Y
  change TrivialForm.eval (𝔽 := K) (V := M) t Xₘ = _
  rw [Restriction.restrict, hincludeU] at hambU hlocalU
  change f Xₘ = _ at hlocalW
  exact hambU.trans (hlocalU.symm.trans hlocalW)

/-- Solving only the fixed-point mixed-constructor problem discharges the
original propagated-point reconstruction law. -/
theorem propagatedPointReconstructionLaw_of_fixedPoint_constructor_gluing
    (universeWitness : Type uM)
    (hglue : FixedPointPointMarkerConstructorGluingLaw K universeWitness) :
    PropagatedPointReconstructionLaw K universeWitness := by
  intro M _ _ _ k n f data h2k hkn hnM huniform hpropagated
  obtain ⟨p, sign, hall⟩ := hpropagated
  obtain ⟨t, ht⟩ := hglue M data h2k hkn hnM huniform p sign hall
  exact hasAmbientReconstruction_of_fixedPoint_reconstruction
    K data (by omega) hnM p t ht

/-- The pure-point subcase of propagated-point reconstruction.  If no local
form carries a covector marker, the propagated sign determines the ambient
point or point-complement constructor. -/
theorem hasAmbientReconstruction_of_propagatedPoint_of_covectorMarkers_none
    {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (hkn : k + 1 ≤ n) (hnM : n ≤ Module.finrank K M)
    (p : Point K M) (sign : PointMarkerSign)
    (hall : ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
      CanonicalPointMarkerMatches K data p sign W)
    (hcovnone : ∀ W : Grassmannian K M n,
      data.covectorMarker W = none) :
    HasAmbientReconstruction K data := by
  cases sign with
  | plus =>
      apply hasAmbientReconstruction_of_fixedPoint_reconstruction
        K data hkn hnM p (.point p)
      intro W
      have hm := hall W
      have hc := hcovnone W.1
      unfold CanonicalPointMarkerMatches at hm
      change TrivialForm.canonicalCovectorMarker K W.1.1
          (data.trivialization W.1).form = none at hc
      have hform : (data.trivialization W.1).form =
          .point (RestrictionTable.containedPoint K M W.1.1 p W.2) := by
        cases h : (data.trivialization W.1).form <;>
          simp_all [CoherentLocalClassification.pointMarker,
            TrivialForm.canonicalPointMarker,
            TrivialForm.canonicalCovectorMarker]
      rw [hform]
      funext X
      exact RestrictionTable.restrictsTo_point_of_mem
        K M W.1.1 p W.2 X
  | minus =>
      apply hasAmbientReconstruction_of_fixedPoint_reconstruction
        K data hkn hnM p (.pointComplement p)
      intro W
      have hm := hall W
      have hc := hcovnone W.1
      unfold CanonicalPointMarkerMatches at hm
      change TrivialForm.canonicalCovectorMarker K W.1.1
          (data.trivialization W.1).form = none at hc
      have hform : (data.trivialization W.1).form =
          .pointComplement
            (RestrictionTable.containedPoint K M W.1.1 p W.2) := by
        cases h : (data.trivialization W.1).form <;>
          simp_all [CoherentLocalClassification.pointMarker,
            TrivialForm.canonicalPointMarker,
            TrivialForm.canonicalCovectorMarker]
      rw [hform]
      funext X
      exact RestrictionTable.restrictsTo_pointComplement_of_mem
        K M W.1.1 p W.2 X

private noncomputable def fixedPointRep
    {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (p : Point K M)
    (W : GrassmannGraph.fixedPointSet K M (k := n) p) : W.1.1 :=
  ⟨p.rep, W.2 (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep)⟩

private theorem covectorMarker_nonzero_at_fixedPoint
    {M : Type*} [AddCommGroup M] [Module K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (p : Point K M) (sign : PointMarkerSign)
    (W : GrassmannGraph.fixedPointSet K M (k := n) p)
    (hpoint : CanonicalPointMarkerMatches K data p sign W)
    (s : Covector K W.1.1) (hs : data.covectorMarker W.1 = some s) :
    s.rep (fixedPointRep K p W) ≠ 0 := by
  intro hz
  have hrepne : (fixedPointRep K p W : W.1.1) ≠ 0 := by
    intro hzero
    apply p.rep_nonzero
    exact Subtype.ext_iff.mp hzero
  have hmk : Projectivization.mk K (fixedPointRep K p W) hrepne =
      RestrictionTable.containedPoint K M W.1.1 p W.2 := by
    apply Projectivization.map_injective W.1.1.subtype W.1.1.injective_subtype
    change Restriction.includePoint W.1.1
        (Projectivization.mk K (fixedPointRep K p W) hrepne) =
      Restriction.includePoint W.1.1
        (RestrictionTable.containedPoint K M W.1.1 p W.2)
    rw [RestrictionTable.include_containedPoint K M W.1.1 p W.2]
    change Projectivization.mk K p.rep _ = p
    exact p.mk_rep
  unfold CanonicalPointMarkerMatches at hpoint
  change TrivialForm.canonicalCovectorMarker K W.1.1
      (data.trivialization W.1).form = some s at hs
  cases h : (data.trivialization W.1).form <;>
    simp_all [CoherentLocalClassification.pointMarker,
      TrivialForm.canonicalPointMarker,
      TrivialForm.canonicalCovectorMarker]
  all_goals
    subst_vars
    apply ‹¬Incident K W.1.1 _ _›
    rw [hpoint.2, ← hmk, Incident, Projectivization.submodule_mk,
      Submodule.span_le]
    rw [Set.singleton_subset_iff, Projectivization.submodule_eq]
    exact (RestrictionTable.mem_span_dualCoannihilator_iff
      K _ _).2 hz

private theorem fixedPoint_covectorMarker_eq_none_or_all_some
    {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k n : ℕ} {f : Grassmannian K M k → ℝ}
    (data : CoherentLocalClassification (n := n) K M f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (huniform : ∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
      data.toLocalClassification.localPolarity W = s)
    (p : Point K M) (sign : PointMarkerSign)
    (hall : ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
      CanonicalPointMarkerMatches K data p sign W) :
    (∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
        data.covectorMarker W.1 = none) ∨
      (∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
        ∃ s, data.covectorMarker W.1 = some s) := by
  classical
  let compat := RestrictionTable.adjacentCanonicalCovectorProjectiveCompatibility
    K data h2k hkn huniform
  have hedge : ∀ ⦃W W' : GrassmannGraph.fixedPointSet K M (k := n) p⦄,
      GrassmannGraph.Adjacent K M W.1 W'.1 →
        (data.covectorMarker W.1 = none ↔
          data.covectorMarker W'.1 = none) := by
    intro W W' hWW'
    constructor
    · intro hW
      cases hW' : data.covectorMarker W'.1 with
      | none => rfl
      | some s =>
          have hs := covectorMarker_nonzero_at_fixedPoint K data p sign W'
            (hall W') s hW'
          rcases compat hWW' with hzero | ⟨a, ha⟩
          · exact False.elim (hs (by
              simpa [RestrictionTable.canonicalCovectorFunctional,
                fixedPointRep, hW'] using
                (hzero p.rep (fixedPointRep K p W).2
                  (fixedPointRep K p W').2).2))
          · have hp := ha p.rep (fixedPointRep K p W).2
                (fixedPointRep K p W').2
            simp [RestrictionTable.canonicalCovectorFunctional, hW, hW'] at hp
            exact False.elim (hs (by
              change s.rep (fixedPointRep K p W') = 0
              simpa only [fixedPointRep] using hp))
    · intro hW'
      have hs := (GrassmannGraph.adjacent_symm K M).symm W.1 W'.1 hWW'
      exact (by
        -- Apply the already proved direction with the endpoints reversed.
        cases hW : data.covectorMarker W.1 with
        | none => rfl
        | some s =>
            have hsne := covectorMarker_nonzero_at_fixedPoint K data p sign W
              (hall W) s hW
            rcases compat hs with hzero | ⟨a, ha⟩
            · exact False.elim (hsne (by
                simpa [RestrictionTable.canonicalCovectorFunctional,
                  fixedPointRep, hW] using
                  (hzero p.rep (fixedPointRep K p W').2
                    (fixedPointRep K p W).2).2))
            · have hp := ha p.rep (fixedPointRep K p W').2
                  (fixedPointRep K p W).2
              simp [RestrictionTable.canonicalCovectorFunctional, hW', hW] at hp
              exact False.elim (hsne (by
                change s.rep (fixedPointRep K p W) = 0
                simpa only [fixedPointRep] using hp)))
  have hfixed := (markerPropagationGraphs_available K (by omega) hnM).1
  by_cases hex : ∃ W : GrassmannGraph.fixedPointSet K M (k := n) p,
      data.covectorMarker W.1 = none
  · left
    obtain ⟨W₀, hW₀⟩ := hex
    intro W
    have heq := GrassmannGraph.localInvariant_constant_on_fixedPoint K M
      hfixed p (fun U => data.covectorMarker U.1 = none)
        (fun {_ _} h => propext (hedge h)) W₀ W
    exact Eq.mp heq hW₀
  · right
    intro W
    cases hW : data.covectorMarker W.1 with
    | none => exact False.elim (hex ⟨W, hW⟩)
    | some s => exact ⟨s, rfl⟩

set_option maxHeartbeats 800000 in
/-- The canonical covector marker on point-bearing containers can be
normalized at the propagated point; the normalized representatives glue and
reconstruct the mixed constructor. -/
theorem fixedPointPointMarkerConstructorGluingLaw
    (universeWitness : Type uM) :
    FixedPointPointMarkerConstructorGluingLaw K universeWitness := by
  classical
  intro M _ _ _ k n f data h2k hkn hnM huniform p sign hall
  rcases fixedPoint_covectorMarker_eq_none_or_all_some
    K data h2k hkn hnM huniform p sign hall with hnone | hsome
  · cases sign with
    | plus =>
        refine ⟨.point p, fun W => ?_⟩
        have hm := hall W
        have hc := hnone W
        unfold CanonicalPointMarkerMatches at hm
        change TrivialForm.canonicalCovectorMarker K W.1.1
          (data.trivialization W.1).form = none at hc
        have hform : (data.trivialization W.1).form =
            .point (RestrictionTable.containedPoint K M W.1.1 p W.2) := by
          cases h : (data.trivialization W.1).form <;>
            simp_all [CoherentLocalClassification.pointMarker,
              TrivialForm.canonicalPointMarker,
              TrivialForm.canonicalCovectorMarker]
        rw [hform]
        funext X
        exact RestrictionTable.restrictsTo_point_of_mem
          K M W.1.1 p W.2 X
    | minus =>
        refine ⟨.pointComplement p, fun W => ?_⟩
        have hm := hall W
        have hc := hnone W
        unfold CanonicalPointMarkerMatches at hm
        change TrivialForm.canonicalCovectorMarker K W.1.1
          (data.trivialization W.1).form = none at hc
        have hform : (data.trivialization W.1).form =
            .pointComplement
              (RestrictionTable.containedPoint K M W.1.1 p W.2) := by
          cases h : (data.trivialization W.1).form <;>
            simp_all [CoherentLocalClassification.pointMarker,
              TrivialForm.canonicalPointMarker,
              TrivialForm.canonicalCovectorMarker]
        rw [hform]
        funext X
        exact RestrictionTable.restrictsTo_pointComplement_of_mem
          K M W.1.1 p W.2 X
  · choose s hs using hsome
    have hsp (W : GrassmannGraph.fixedPointSet K M (k := n) p) :
        (s W).rep (fixedPointRep K p W) ≠ 0 :=
      covectorMarker_nonzero_at_fixedPoint K data p sign W (hall W) (s W) (hs W)
    let g : ∀ W : GrassmannGraph.fixedPointSet K M (k := n) p,
        Module.Dual K W.1.1 := fun W =>
      normalizeFunctionalAt K (fixedPointRep K p W) (s W).rep
    have hadj : ∀ ⦃W W' : GrassmannGraph.fixedPointSet K M (k := n) p⦄,
        GrassmannGraph.Adjacent K M W.1 W'.1 →
          ∀ (x : M) (hxW : x ∈ W.1.1) (hxW' : x ∈ W'.1.1),
            g W ⟨x, hxW⟩ = g W' ⟨x, hxW'⟩ := by
      intro W W' hWW' x hxW hxW'
      let compat := RestrictionTable.adjacentCanonicalCovectorProjectiveCompatibility
        K data h2k hkn huniform
      rcases compat hWW' with hzero | ⟨a, ha⟩
      · exact False.elim ((hsp W) (by
          simpa [RestrictionTable.canonicalCovectorFunctional,
            fixedPointRep, hs W] using
            (hzero p.rep (fixedPointRep K p W).2
              (fixedPointRep K p W').2).1))
      · have hx := ha x hxW hxW'
        have hp := ha p.rep (fixedPointRep K p W).2
          (fixedPointRep K p W').2
        simp [RestrictionTable.canonicalCovectorFunctional, hs W, hs W'] at hx hp
        have hp' : (s W).rep (fixedPointRep K p W) =
            (a : K) * (s W').rep (fixedPointRep K p W') := by
          simpa only [fixedPointRep] using hp
        change ((s W).rep (fixedPointRep K p W))⁻¹ * (s W).rep ⟨x, hxW⟩ =
          ((s W').rep (fixedPointRep K p W'))⁻¹ * (s W').rep ⟨x, hxW'⟩
        rw [hx, hp']
        field_simp [hsp W', a.ne_zero]
    let F := RestrictionTable.FixedPointCompatibleFunctionalFamily.of_adjacentCompatible
      K (by omega) hnM g hadj
    obtain ⟨φ, hφ⟩ :=
      RestrictionTable.FixedPointCompatibleFunctionalFamily.exists_ambientFunctional
        K F (by omega) hnM
    obtain ⟨U, hpU, hUdim⟩ :=
      GrassmannGraph.hasSubspaceExtension_finiteDimensional K M p.submodule n
        (by simpa [p.finrank_submodule] using (show 1 ≤ n by omega)) hnM
    let W₀ : GrassmannGraph.fixedPointSet K M (k := n) p :=
      ⟨⟨U, hUdim⟩, hpU⟩
    have hφp : φ p.rep = 1 := by
      have hv := LinearMap.congr_fun (hφ W₀) (fixedPointRep K p W₀)
      change φ p.rep = g W₀ (fixedPointRep K p W₀) at hv
      simpa [g, normalizeFunctionalAt_self K _ _ (hsp W₀)] using hv
    have hφne : φ ≠ 0 := by
      intro hz
      have := LinearMap.congr_fun hz p.rep
      simp [hφp] at this
    let r : Covector K M := Projectivization.mk K φ hφne
    have hpr : ¬Incident K M p r := by
      intro hi
      have hpker := hi (by
        rw [Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self p.rep)
      rw [show r = Projectivization.mk K φ hφne from rfl,
        Projectivization.submodule_mk,
        RestrictionTable.mem_span_dualCoannihilator_iff] at hpker
      exact zero_ne_one (hpker.symm.trans hφp)
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K φ hφne
    have ha' : (a : K) • φ = r.rep := by
      simpa only [r, Units.smul_def] using ha
    have hrestrict (W : GrassmannGraph.fixedPointSet K M (k := n) p) :
        ∃ hr : W.1.1.subtype.dualMap r.rep ≠ 0,
          RestrictionTable.restrictedCovector K M W.1.1 r hr = s W := by
      have heq : W.1.1.subtype.dualMap r.rep =
          ((a : K) * ((s W).rep (fixedPointRep K p W))⁻¹) • (s W).rep := by
        have hh := hφ W
        change W.1.1.subtype.dualMap φ = g W at hh
        rw [← ha', LinearMap.map_smul, hh]
        ext x
        simp [g, normalizeFunctionalAt, mul_assoc]
      have hr : W.1.1.subtype.dualMap r.rep ≠ 0 := by
        rw [heq]
        exact smul_ne_zero (mul_ne_zero a.ne_zero (inv_ne_zero (hsp W)))
          (s W).rep_nonzero
      refine ⟨hr, ?_⟩
      unfold RestrictionTable.restrictedCovector
      rw [← (s W).mk_rep]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      exact ⟨((a : K) * ((s W).rep (fixedPointRep K p W))⁻¹), heq.symm⟩
    cases sign with
    | plus =>
        refine ⟨.pointHyperplane p r hpr, fun W => ?_⟩
        obtain ⟨hr, hrs⟩ := hrestrict W
        have hm := hall W
        have hq : ¬Incident K W.1.1
            (RestrictionTable.containedPoint K M W.1.1 p W.2) (s W) := by
          rw [← hrs]
          intro hi
          exact hpr ((RestrictionTable.incident_containedPoint_restrictedCovector_iff
            K M W.1.1 p r W.2 hr).1 hi)
        have hform : (data.trivialization W.1).form =
            .pointHyperplane (RestrictionTable.containedPoint K M W.1.1 p W.2)
              (s W) hq := by
          unfold CanonicalPointMarkerMatches at hm
          have hc := hs W
          change TrivialForm.canonicalCovectorMarker K W.1.1
            (data.trivialization W.1).form = some (s W) at hc
          cases h : (data.trivialization W.1).form <;>
            simp_all [CoherentLocalClassification.pointMarker,
              TrivialForm.canonicalPointMarker, TrivialForm.canonicalCovectorMarker]
        rw [hform]
        funext X
        exact RestrictionTable.restrictsTo_pointHyperplane K M W.1.1 p r hpr
          _ (s W) _ (RestrictionTable.restrictsTo_point_of_mem K M W.1.1 p W.2)
          (by
            rw [← hrs]
            exact RestrictionTable.restrictsTo_hyperplane_of_covectorRestriction
              K M W.1.1 r _ (RestrictionTable.restrictedCovector_restrictsTo
                K M W.1.1 k r hr)) X
    | minus =>
        refine ⟨.pointHyperplaneComplement p r hpr, fun W => ?_⟩
        obtain ⟨hr, hrs⟩ := hrestrict W
        have hm := hall W
        have hq : ¬Incident K W.1.1
            (RestrictionTable.containedPoint K M W.1.1 p W.2) (s W) := by
          rw [← hrs]
          intro hi
          exact hpr ((RestrictionTable.incident_containedPoint_restrictedCovector_iff
            K M W.1.1 p r W.2 hr).1 hi)
        have hform : ∃ hq, (data.trivialization W.1).form =
            .pointHyperplaneComplement
              (RestrictionTable.containedPoint K M W.1.1 p W.2) (s W) hq := by
          unfold CanonicalPointMarkerMatches at hm
          have hc := hs W
          change TrivialForm.canonicalCovectorMarker K W.1.1
            (data.trivialization W.1).form = some (s W) at hc
          cases h : (data.trivialization W.1).form <;>
            simp_all [CoherentLocalClassification.pointMarker,
              TrivialForm.canonicalPointMarker, TrivialForm.canonicalCovectorMarker]
        obtain ⟨hq, hform⟩ := hform
        rw [hform]
        funext X
        exact RestrictionTable.restrictsTo_pointHyperplaneComplement K M W.1.1
          p r hpr _ (s W) hq
          (RestrictionTable.restrictsTo_pointHyperplane K M W.1.1 p r hpr
            _ (s W) hq (RestrictionTable.restrictsTo_point_of_mem K M W.1.1 p W.2)
            (by
              rw [← hrs]
              exact RestrictionTable.restrictsTo_hyperplane_of_covectorRestriction
                K M W.1.1 r _ (RestrictionTable.restrictedCovector_restrictsTo
                  K M W.1.1 k r hr))) X

/-- The propagated-point reconstruction obligation is fully discharged. -/
theorem propagatedPointReconstructionLaw
    (universeWitness : Type uM) :
    PropagatedPointReconstructionLaw K universeWitness :=
  propagatedPointReconstructionLaw_of_fixedPoint_constructor_gluing
    K universeWitness (fixedPointPointMarkerConstructorGluingLaw K universeWitness)

/-- Point-bearing local classifications glue without any residual hypothesis:
the canonical edge law propagates the point, and the reconstruction theorem
glues its normalized covector component. -/
theorem pointBearingMarkerGluingLaw
    (universeWitness : Type uM) :
    PointBearingMarkerGluingLaw K universeWitness :=
  pointBearingMarkerGluingLaw_of_edge_and_reconstruction K universeWitness
    (canonicalPointMarkerEdgeLaw K universeWitness)
    (propagatedPointReconstructionLaw K universeWitness)

end GrassmannDegreeOne
