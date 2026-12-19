import GrassmannDegreeOne.CovectorFamilyGluing
import GrassmannDegreeOne.AmbientMarkerGluing
import GrassmannDegreeOne.MultiplicativeGraphCocycle

/-! # Corrected gluing interface for canonical covector markers -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

/-- Actual local functional representatives for the intrinsic optional
covector markers.  The zero functional represents absence of a covector
marker; present projective markers are represented up to a nonzero scale.
Exact overlap compatibility is the cocycle-normalization obligation. -/
structure CompatibleCanonicalCovectorRepresentatives
    (data : CoherentLocalClassification (n := n) K M f) extends
    CompatibleLocalFunctionalFamily K (M := M) n where
  marker_spec : ∀ W : Grassmannian K M n,
    match data.covectorMarker W with
    | none => functional W = 0
    | some s => ∃ a : Kˣ, functional W = (a : K) • s.rep

namespace CompatibleCanonicalCovectorRepresentatives

variable [FiniteDimensional K M]

/-- Correct replacement for propagation of an arbitrary seed extension.
A normalized compatible family glues to one ambient projective covector.  Its
restriction vanishes exactly on the zero local representatives, and every
present intrinsic marker is its canonical projective restriction. -/
theorem exists_ambientCovector
    (data : CoherentLocalClassification (n := n) K M f)
    (F : CompatibleCanonicalCovectorRepresentatives K data)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (W₀ : Grassmannian K M n) (s₀ : Covector K W₀.1)
    (hseed : data.covectorMarker W₀ = some s₀) :
    ∃ r : Covector K M,
      (∀ W : Grassmannian K M n,
        data.covectorMarker W = none → W.1.subtype.dualMap r.rep = 0) ∧
      (∀ (W : Grassmannian K M n) (s : Covector K W.1),
        data.covectorMarker W = some s →
          ∃ hr : W.1.subtype.dualMap r.rep ≠ 0,
            restrictedCovector K M W.1 r hr = s) := by
  let L : CompatibleLocalFunctionalFamily K (M := M) n := F.toCompatibleLocalFunctionalFamily
  obtain ⟨φ, hφ⟩ :=
    CompatibleLocalFunctionalFamily.exists_ambientFunctional K L h2n hnM
  obtain ⟨b₀, hb₀⟩ := by
    simpa [hseed] using F.marker_spec W₀
  have hφne : φ ≠ 0 := by
    intro hzero
    have hz := hφ W₀
    rw [hzero, LinearMap.map_zero] at hz
    have : (b₀ : K) • s₀.rep = 0 := hb₀ ▸ hz.symm
    exact s₀.rep_nonzero
      ((smul_eq_zero.mp this).resolve_left b₀.ne_zero)
  let r : Covector K M := Projectivization.mk K φ hφne
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K φ hφne
  have ha' : (a : K) • φ = r.rep := by
    simpa only [r, Units.smul_def] using ha
  refine ⟨r, ?_, ?_⟩
  · intro W hnone
    have hzero : F.functional W = 0 := by
      simpa [hnone] using F.marker_spec W
    calc
      W.1.subtype.dualMap r.rep =
          W.1.subtype.dualMap ((a : K) • φ) := by rw [ha']
      _ = (a : K) • W.1.subtype.dualMap φ := by rw [LinearMap.map_smul]
      _ = (a : K) • F.functional W := by rw [hφ W]
      _ = 0 := by rw [hzero, smul_zero]
  · intro W s hsome
    obtain ⟨b, hb⟩ := by
      simpa [hsome] using F.marker_spec W
    have hrestrict : W.1.subtype.dualMap r.rep =
        ((a : K) * (b : K)) • s.rep := by
      calc
        W.1.subtype.dualMap r.rep =
            W.1.subtype.dualMap ((a : K) • φ) := by rw [ha']
        _ = (a : K) • W.1.subtype.dualMap φ := by rw [LinearMap.map_smul]
        _ = (a : K) • F.functional W := by rw [hφ W]
        _ = (a : K) • ((b : K) • s.rep) := by rw [hb]
        _ = ((a : K) * (b : K)) • s.rep := by rw [mul_smul]
    have hr : W.1.subtype.dualMap r.rep ≠ 0 := by
      rw [hrestrict]
      exact smul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) s.rep_nonzero
    refine ⟨hr, ?_⟩
    unfold restrictedCovector
    rw [← s.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    exact ⟨((a : K) * (b : K)), hrestrict.symm⟩

end CompatibleCanonicalCovectorRepresentatives

/-- The unnormalized functional representative extracted from an optional
intrinsic covector marker. -/
noncomputable def canonicalCovectorFunctional
    (data : CoherentLocalClassification (n := n) K M f)
    (W : Grassmannian K M n) : Module.Dual K W.1 :=
  (data.covectorMarker W).elim 0 fun s => s.rep

/-- The precise remaining cocycle problem.  Choose one nonzero scalar per
container so that the resulting representatives agree on every adjacent
overlap.  Fixed-point connectivity then upgrades adjacent agreement to all
overlaps automatically. -/
structure AdjacentCanonicalCovectorScaleNormalization
    (data : CoherentLocalClassification (n := n) K M f) where
  scale : Grassmannian K M n → Kˣ
  compatible : ∀ ⦃W W' : Grassmannian K M n⦄,
      GrassmannGraph.Adjacent K M W W' →
        ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
          (scale W : K) • canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
            (scale W' : K) • canonicalCovectorFunctional K data W' ⟨x, hxW'⟩

/-- Oriented projective proportionality ratios on adjacent overlaps, together
with the path-independence condition needed to normalize them globally. -/
structure AdjacentCanonicalCovectorRatioCocycle
    (data : CoherentLocalClassification (n := n) K M f) where
  ratios : GrassmannDegreeOne.SimpleGraph.EdgeRatios
    (GrassmannGraph.graph K M n) Kˣ
  overlap : ∀ ⦃W W' : Grassmannian K M n⦄
      (hWW' : GrassmannGraph.Adjacent K M W W'),
        ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
          canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
            ((ratios.ratio hWW' : Kˣ) : K) •
              canonicalCovectorFunctional K data W' ⟨x, hxW'⟩
  cycle_one : ratios.CycleProductOne

/-- A path-independent edge-ratio cocycle supplies the required vertex
normalization. -/
noncomputable def AdjacentCanonicalCovectorRatioCocycle.toScaleNormalization
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (C : AdjacentCanonicalCovectorRatioCocycle K data)
    (hnM : n ≤ Module.finrank K M) :
    AdjacentCanonicalCovectorScaleNormalization K data := by
  classical
  have hconn := GrassmannGraph.graph_preconnected_finiteDimensional K n M hnM
  let hex :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional K M
      (⊥ : Submodule K M) n (by simp) hnM
  let U : Submodule K M := Classical.choose hex
  have hUdim : Module.finrank K U = n := (Classical.choose_spec hex).2
  letI : Nonempty (Grassmannian K M n) := ⟨⟨U, hUdim⟩⟩
  let scale := GrassmannDegreeOne.SimpleGraph.EdgeRatios.vertexScaleOfCycleProductOne
    (GrassmannGraph.graph K M n) C.ratios hconn
  refine { scale := scale, compatible := ?_ }
  intro W W' hWW' x hxW hxW'
  have hvertex :=
    GrassmannDegreeOne.SimpleGraph.EdgeRatios.vertexScaleOfCycleProductOne_mul_ratio
      (GrassmannGraph.graph K M n) C.ratios hconn C.cycle_one hWW'
  have hvertexK : (scale W : K) * (C.ratios.ratio hWW' : K) =
      (scale W' : K) := congrArg (fun z : Kˣ => (z : K)) hvertex
  calc
    (scale W : K) • canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
        (scale W : K) • ((C.ratios.ratio hWW' : K) •
          canonicalCovectorFunctional K data W' ⟨x, hxW'⟩) := by
      rw [C.overlap hWW' x hxW hxW']
    _ = ((scale W : K) * (C.ratios.ratio hWW' : K)) •
          canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ := by
      rw [mul_smul]
    _ = (scale W' : K) •
          canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ := by
      rw [hvertexK]

/-- Adjacent scale normalization constructs the exact representative family
consumed by the corrected gluing theorem. -/
noncomputable def compatibleCanonicalCovectorRepresentatives_of_normalization
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hnorm : AdjacentCanonicalCovectorScaleNormalization K data) :
    CompatibleCanonicalCovectorRepresentatives K data := by
  classical
  let g : ∀ W : Grassmannian K M n, Module.Dual K W.1 :=
    fun W => (hnorm.scale W : K) • canonicalCovectorFunctional K data W
  let L := CompatibleLocalFunctionalFamily.of_adjacentCompatible
    K h2n hnM g (by
      intro W W' hWW' x hxW hxW'
      exact hnorm.compatible hWW' x hxW hxW')
  refine
    { toCompatibleLocalFunctionalFamily := L
      marker_spec := ?_ }
  intro W
  cases hm : data.covectorMarker W with
  | none =>
      change g W = 0
      simp [g, canonicalCovectorFunctional, hm]
  | some s =>
      refine ⟨hnorm.scale W, ?_⟩
      change g W = (hnorm.scale W : K) • s.rep
      simp [g, canonicalCovectorFunctional, hm]

/-- The remaining covector Step-3 input, stated without the false arbitrary
ambient-extension edge law: intrinsic optional covector markers have exact
compatible functional representatives. -/
def CovectorBearingMarkerGluingLaw (_universeWitness : Type uM) : Prop :=
  ∀ (M : Type uM) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n →
      (∃ s : RestrictionPolarity,
        ∀ W : Grassmannian K M n,
          data.toLocalClassification.localPolarity W = s) →
      Nonempty (CompatibleCanonicalCovectorRepresentatives K data)

/-- Once the scale-cocycle lemma is supplied, the corrected covector-bearing
marker gluing law follows immediately. -/
theorem covectorBearingMarkerGluingLaw_of_scaleNormalization
    (universeWitness : Type uM)
    (hnorm : ∀ (M : Type uM) [AddCommGroup M] [Module K M]
      [FiniteDimensional K M],
      ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
        (data : CoherentLocalClassification (n := n) K M f),
        2 ≤ k → k + 2 ≤ n →
        (∃ s : RestrictionPolarity,
          ∀ W : Grassmannian K M n,
            data.toLocalClassification.localPolarity W = s) →
        Nonempty (AdjacentCanonicalCovectorScaleNormalization K data)) :
    CovectorBearingMarkerGluingLaw K universeWitness := by
  intro M _ _ _ k n f data h2k hkn huniform
  have h2n : 2 ≤ n := by omega
  by_cases hnM : n ≤ Module.finrank K M
  · obtain ⟨hscale⟩ := hnorm M data h2k hkn huniform
    exact ⟨compatibleCanonicalCovectorRepresentatives_of_normalization
      K data h2n hnM hscale⟩
  · have hempty (W : Grassmannian K M n) : False := by
      apply hnM
      rw [← W.2]
      exact Submodule.finrank_le (R := K) W.1
    refine ⟨{
      toCompatibleLocalFunctionalFamily := {
        functional := fun W => (hempty W).elim
        compatible := by intro W; exact (hempty W).elim }
      marker_spec := by intro W; exact (hempty W).elim }⟩

end RestrictionTable

end GrassmannDegreeOne
