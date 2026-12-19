import GrassmannDegreeOne.AdjacentCovectorProjectiveCompatibility
import GrassmannDegreeOne.CoefficientPlacementTriviality

/-! # Scalar-free gluing of local covector kernels -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

/-- Projective overlap compatibility preserves the zero value of a local
functional across an adjacent common container. -/
theorem canonicalCovectorFunctional_zero_iff_of_adjacent
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    {W W' : Grassmannian K M n}
    (hWW' : GrassmannGraph.Adjacent K M W W')
    (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1) :
    canonicalCovectorFunctional K data W ⟨x, hxW⟩ = 0 ↔
      canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ = 0 := by
  rcases hcompat hWW' with hzero | ⟨a, ha⟩
  · exact ⟨fun _ => (hzero x hxW hxW').2,
      fun _ => (hzero x hxW hxW').1⟩
  · rw [ha x hxW hxW']
    exact smul_eq_zero.trans (or_iff_right a.ne_zero)

/-- The local-kernel condition for a fixed ambient vector is independent of
the `n`-container containing it. -/
theorem canonicalCovectorFunctional_zero_iff
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    (W W' : Grassmannian K M n) (x : M)
    (hxW : x ∈ W.1) (hxW' : x ∈ W'.1) :
    canonicalCovectorFunctional K data W ⟨x, hxW⟩ = 0 ↔
      canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ = 0 := by
  by_cases hx : x = 0
  · subst x
    change canonicalCovectorFunctional K data W 0 = 0 ↔
      canonicalCovectorFunctional K data W' 0 = 0
    simp
  · let p : Point K M := Projectivization.mk K x hx
    have hpW : memSubspace K M p W.1 := by
      rw [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hxW
    have hpW' : memSubspace K M p W'.1 := by
      rw [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hxW'
    let WX : GrassmannGraph.fixedPointSet K M (k := n) p := ⟨W, hpW⟩
    let WY : GrassmannGraph.fixedPointSet K M (k := n) p := ⟨W', hpW'⟩
    let z : GrassmannGraph.fixedPointSet K M (k := n) p → Prop :=
      fun A => canonicalCovectorFunctional K data A.1
        ⟨x, A.2 (by
          rw [Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self x)⟩ = 0
    have hfixed := (markerPropagationGraphs_available K h2n hnM).1
    have heq := GrassmannGraph.localInvariant_constant_on_fixedPoint K M
      hfixed p z (by
        intro A B hAB
        apply propext
        exact canonicalCovectorFunctional_zero_iff_of_adjacent
          K data hcompat hAB x _ _) WX WY
    exact iff_of_eq heq

/-- The globally glued kernel: a vector belongs when every container
containing it evaluates to zero. -/
def globalCovectorKernel
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data) :
    Submodule K M where
  carrier := {x | ∀ (W : Grassmannian K M n) (hx : x ∈ W.1),
    canonicalCovectorFunctional K data W ⟨x, hx⟩ = 0}
  zero_mem' := by
    intro W hx
    change canonicalCovectorFunctional K data W 0 = 0
    exact map_zero _
  add_mem' := by
    intro x y hx hy W hxyW
    let N : Submodule K M := (K ∙ x) ⊔ (K ∙ y)
    have hNn : Module.finrank K N ≤ n := by
      calc
        Module.finrank K N ≤ Module.finrank K (K ∙ x) +
            Module.finrank K (K ∙ y) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ 2 := by
          have hx' : Module.finrank K (K ∙ x) ≤ 1 := by
            simpa using (finrank_span_le_card ({x} : Set M) (R := K))
          have hy' : Module.finrank K (K ∙ y) ≤ 1 := by
            simpa using (finrank_span_le_card ({y} : Set M) (R := K))
          omega
        _ ≤ n := h2n
    obtain ⟨U, hNU, hUdim⟩ :=
      GrassmannGraph.hasSubspaceExtension_finiteDimensional K M N n hNn hnM
    let A : Grassmannian K M n := ⟨U, hUdim⟩
    have hxA : x ∈ A.1 := hNU
      ((show K ∙ x ≤ N from le_sup_left) (Submodule.mem_span_singleton_self x))
    have hyA : y ∈ A.1 := hNU
      ((show K ∙ y ≤ N from le_sup_right) (Submodule.mem_span_singleton_self y))
    have hxyA : x + y ∈ A.1 := A.1.add_mem hxA hyA
    have hzA : canonicalCovectorFunctional K data A ⟨x + y, hxyA⟩ = 0 := by
      change canonicalCovectorFunctional K data A
        (⟨x, hxA⟩ + ⟨y, hyA⟩) = 0
      rw [map_add, hx A hxA, hy A hyA, add_zero]
    exact (canonicalCovectorFunctional_zero_iff K data h2n hnM hcompat
      A W (x + y) hxyA hxyW).1 hzA
  smul_mem' := by
    intro a x hx W haxW
    by_cases ha : a = 0
    · subst a
      rw [show (⟨0 • x, haxW⟩ : W.1) = 0 by
        apply Subtype.ext
        simp]
      exact map_zero _
    · have hxW : x ∈ W.1 := by
        have := W.1.smul_mem a⁻¹ haxW
        simpa [inv_smul_smul₀ ha] using this
      change canonicalCovectorFunctional K data W (a • ⟨x, hxW⟩) = 0
      rw [map_smul, hx W hxW, smul_zero]

/-- On every container, the global kernel is exactly the zero locus of the
raw local functional. -/
theorem mem_globalCovectorKernel_iff
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    (W : Grassmannian K M n) (x : M) (hxW : x ∈ W.1) :
    x ∈ globalCovectorKernel K data h2n hnM hcompat ↔
      canonicalCovectorFunctional K data W ⟨x, hxW⟩ = 0 := by
  constructor
  · intro hx
    exact hx W hxW
  · intro hx U hxU
    exact (canonicalCovectorFunctional_zero_iff K data h2n hnM hcompat
      W U x hxW hxU).1 hx

/-- Any present intrinsic covector marker witnesses that the glued global
kernel is a proper submodule. -/
theorem globalCovectorKernel_ne_top_of_marker
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    (W : Grassmannian K M n) (s : Covector K W.1)
    (hm : data.covectorMarker W = some s) :
    globalCovectorKernel K data h2n hnM hcompat ≠ ⊤ := by
  obtain ⟨x, hx⟩ : ∃ x : W.1, s.rep x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply s.rep_nonzero
    ext x
    exact hall x
  intro htop
  have hxH : (x : M) ∈ globalCovectorKernel K data h2n hnM hcompat := by
    rw [htop]
    trivial
  have hz := (mem_globalCovectorKernel_iff K data h2n hnM hcompat
    W (x : M) x.2).1 hxH
  exact hx (by simpa [canonicalCovectorFunctional, hm] using hz)

/-- A marker-bearing family has a global kernel of codimension exactly one. -/
theorem globalCovectorKernel_codimension_one
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    (W₀ : Grassmannian K M n) (s₀ : Covector K W₀.1)
    (hm₀ : data.covectorMarker W₀ = some s₀) :
    Module.finrank K (globalCovectorKernel K data h2n hnM hcompat) + 1 =
      Module.finrank K M := by
  let H := globalCovectorKernel K data h2n hnM hcompat
  change Module.finrank K H + 1 = Module.finrank K M
  obtain ⟨x₀, hx₀⟩ : ∃ x : W₀.1, s₀.rep x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply s₀.rep_nonzero
    ext x
    exact hall x
  have hx₀H : (x₀ : M) ∉ H := by
    intro hx
    have hz := (mem_globalCovectorKernel_iff K data h2n hnM hcompat
      W₀ (x₀ : M) x₀.2).1 hx
    exact hx₀ (by simpa [canonicalCovectorFunctional, hm₀] using hz)
  have hx₀ne : (x₀ : M) ≠ 0 := fun hz => hx₀H (hz ▸ H.zero_mem)
  have htop : H ⊔ K ∙ (x₀ : M) = ⊤ := by
    apply top_unique
    intro y hy
    let N : Submodule K M := (K ∙ (x₀ : M)) ⊔ (K ∙ y)
    have hNn : Module.finrank K N ≤ n := by
      calc
        Module.finrank K N ≤ Module.finrank K (K ∙ (x₀ : M)) +
            Module.finrank K (K ∙ y) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ 2 := by
          have hx' : Module.finrank K (K ∙ (x₀ : M)) ≤ 1 := by
            simpa using (finrank_span_le_card ({(x₀ : M)} : Set M) (R := K))
          have hy' : Module.finrank K (K ∙ y) ≤ 1 := by
            simpa using (finrank_span_le_card ({y} : Set M) (R := K))
          omega
        _ ≤ n := h2n
    obtain ⟨U, hNU, hUdim⟩ :=
      GrassmannGraph.hasSubspaceExtension_finiteDimensional K M N n hNn hnM
    let A : Grassmannian K M n := ⟨U, hUdim⟩
    have hxA : (x₀ : M) ∈ A.1 := hNU
      ((show K ∙ (x₀ : M) ≤ N from le_sup_left)
        (Submodule.mem_span_singleton_self (x₀ : M)))
    have hyA : y ∈ A.1 := hNU
      ((show K ∙ y ≤ N from le_sup_right)
        (Submodule.mem_span_singleton_self y))
    let g := canonicalCovectorFunctional K data A
    have hgx : g ⟨(x₀ : M), hxA⟩ ≠ 0 := by
      intro hz
      apply hx₀H
      exact (mem_globalCovectorKernel_iff K data h2n hnM hcompat
        A (x₀ : M) hxA).2 hz
    let c : K := g ⟨y, hyA⟩ / g ⟨(x₀ : M), hxA⟩
    have hdiffA : y - c • (x₀ : M) ∈ A.1 :=
      A.1.sub_mem hyA (A.1.smul_mem c hxA)
    have hzero : g ⟨y - c • (x₀ : M), hdiffA⟩ = 0 := by
      change g (⟨y, hyA⟩ - c • ⟨(x₀ : M), hxA⟩) = 0
      rw [map_sub, map_smul]
      dsimp [c]
      field_simp
      ring
    have hdiffH : y - c • (x₀ : M) ∈ H :=
      (mem_globalCovectorKernel_iff K data h2n hnM hcompat
        A (y - c • (x₀ : M)) hdiffA).2 hzero
    have hcspan : c • (x₀ : M) ∈ K ∙ (x₀ : M) :=
      (K ∙ (x₀ : M)).smul_mem c
        (Submodule.mem_span_singleton_self (x₀ : M))
    have hsum : (y - c • (x₀ : M)) + c • (x₀ : M) ∈
        H ⊔ K ∙ (x₀ : M) :=
      (H ⊔ K ∙ (x₀ : M)).add_mem
        ((show H ≤ H ⊔ K ∙ (x₀ : M) from le_sup_left) hdiffH)
        ((show K ∙ (x₀ : M) ≤ H ⊔ K ∙ (x₀ : M) from le_sup_right) hcspan)
    simpa using hsum
  have hle : Module.finrank K M ≤ Module.finrank K H + 1 := by
    have hsup := Submodule.finrank_add_le_finrank_add_finrank H (K ∙ (x₀ : M))
    rw [htop, finrank_top, finrank_span_singleton hx₀ne] at hsup
    exact hsup
  have hlt : Module.finrank K H < Module.finrank K M := by
    have := Submodule.finrank_lt_finrank_of_lt
      ((lt_top_iff_ne_top).2
        (globalCovectorKernel_ne_top_of_marker K data h2n hnM hcompat W₀ s₀ hm₀))
    simpa [H, finrank_top] using this
  omega

/-- In finite dimension, a projective covector is determined by its kernel. -/
theorem covector_eq_of_dualCoannihilator_eq
    [FiniteDimensional K M] {r s : Covector K M}
    (h : r.submodule.dualCoannihilator =
      s.submodule.dualCoannihilator) :
    r = s := by
  apply Projectivization.submodule_injective
  calc
    r.submodule = r.submodule.dualCoannihilator.dualAnnihilator :=
      (Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := r.submodule)).symm
    _ = s.submodule.dualCoannihilator.dualAnnihilator :=
      congrArg (fun W : Subspace K M => W.dualAnnihilator) h
    _ = s.submodule :=
      Subspace.dualCoannihilator_dualAnnihilator_eq (W := s.submodule)

/-- If one local covector marker is present, the scalar-free global kernel is
the kernel of an ambient covector.  Its restriction table recovers every
local marker: `none` is exactly the zero-restriction branch, while a present
marker is the projectivized restriction. -/
theorem exists_ambientCovector_recovering_markers
    [FiniteDimensional K M]
    (data : CoherentLocalClassification (n := n) K M f)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    (W₀ : Grassmannian K M n) (s₀ : Covector K W₀.1)
    (hm₀ : data.covectorMarker W₀ = some s₀) :
    ∃ r : Covector K M,
      r.submodule.dualCoannihilator =
        globalCovectorKernel K data h2n hnM hcompat ∧
      ∀ W : Grassmannian K M n,
        (data.covectorMarker W = none ↔
          W.1 ≤ r.submodule.dualCoannihilator) ∧
        ∀ s : Covector K W.1, data.covectorMarker W = some s →
          ∃ hr : W.1.subtype.dualMap r.rep ≠ 0,
            restrictedCovector K M W.1 r hr = s := by
  obtain ⟨r, hrkernel⟩ :=
    GeneralQ.CoefficientPlacementTriviality.exists_covector_kernel_eq K M
      (globalCovectorKernel K data h2n hnM hcompat)
      (globalCovectorKernel_codimension_one K data h2n hnM hcompat W₀ s₀ hm₀)
  refine ⟨r, hrkernel, ?_⟩
  intro W
  have habsent : data.covectorMarker W = none ↔
      W.1 ≤ r.submodule.dualCoannihilator := by
    constructor
    · intro hm x hx
      rw [hrkernel]
      apply (mem_globalCovectorKernel_iff K data h2n hnM hcompat
        W (x : M) hx).2
      simp [canonicalCovectorFunctional, hm]
    · intro hW
      cases hm : data.covectorMarker W with
      | none => rfl
      | some s =>
          exfalso
          apply s.rep_nonzero
          ext x
          have hxH : (x : M) ∈
              globalCovectorKernel K data h2n hnM hcompat := by
            rw [← hrkernel]
            exact hW x.2
          have hz := (mem_globalCovectorKernel_iff K data h2n hnM hcompat
            W (x : M) x.2).1 hxH
          simpa [canonicalCovectorFunctional, hm] using hz
  refine ⟨habsent, ?_⟩
  intro s hm
  have hnonzero : W.1.subtype.dualMap r.rep ≠ 0 := by
    intro hz
    have hW : W.1 ≤ r.submodule.dualCoannihilator := by
      intro x hx
      rw [Projectivization.submodule_eq,
        mem_span_dualCoannihilator_iff]
      have heval := DFunLike.congr_fun hz ⟨x, hx⟩
      simpa [LinearMap.dualMap_apply] using heval
    exact Option.some_ne_none s (hm.symm.trans (habsent.2 hW))
  refine ⟨hnonzero, ?_⟩
  apply covector_eq_of_dualCoannihilator_eq K
  ext x
  rw [mem_restrictedCovector_dualCoannihilator K M W.1 r hnonzero x,
    hrkernel,
    mem_globalCovectorKernel_iff K data h2n hnM hcompat W (x : M) x.2]
  rw [Projectivization.submodule_eq, mem_span_dualCoannihilator_iff]
  simp [canonicalCovectorFunctional, hm]

set_option maxHeartbeats 600000
/-- Scalar-free kernel gluing closes the covector-bearing branch of ambient
marker reconstruction.  No arbitrary extension of a seed covector is used. -/
theorem covectorBearingMarkerGluingLaw_kernel
    (universeWitness : Type uM) :
    _root_.GrassmannDegreeOne.CovectorBearingMarkerGluingLaw K universeWitness := by
  classical
  intro M _ _ _ k n f data h2k hkn hnM huniform hpnone hseed
  obtain ⟨W₀, hW₀⟩ := hseed
  cases hm₀ : data.covectorMarker W₀ with
  | none => exact False.elim (hW₀ hm₀)
  | some s₀ =>
      have h2n : 2 ≤ n := by omega
      have hcompat := adjacentCanonicalCovectorProjectiveCompatibility K data
        h2k hkn huniform
      obtain ⟨r, hrkernel, hrecover⟩ :=
        exists_ambientCovector_recovering_markers K data h2n hnM hcompat
          W₀ s₀ hm₀
      obtain ⟨pol, hpol⟩ := huniform
      cases pol with
      | positive =>
          refine ⟨.hyperplaneComplement r, fun W => ?_⟩
          cases hm : data.covectorMarker W with
          | none =>
              have hform : (data.trivialization W).form = .zero := by
                apply eq_zero_of_canonicalMarkers_none K
                · exact hpnone W
                · exact hm
                · exact hpol W
              rw [hform]
              funext X
              exact restrictsTo_hyperplaneComplement_of_le K M W.1 r
                ((hrecover W).1.1 hm) X
          | some s =>
              obtain ⟨hr, hrs⟩ := (hrecover W).2 s hm
              have hform : (data.trivialization W).form =
                  .hyperplaneComplement s := by
                have hp := hpnone W
                have hq := hpol W
                change TrivialForm.canonicalPointMarker K W.1
                  (data.trivialization W).form = none at hp
                change TrivialForm.canonicalCovectorMarker K W.1
                  (data.trivialization W).form = some s at hm
                change TrivialForm.polarity K W.1
                  (data.trivialization W).form = .positive at hq
                cases h : (data.trivialization W).form <;>
                  simp_all [TrivialForm.canonicalPointMarker,
                    TrivialForm.canonicalCovectorMarker, TrivialForm.polarity]
              rw [hform]
              funext X
              exact restrictsTo_hyperplaneComplement_of_covectorRestriction
                K M W.1 r s
                (by
                  rw [← hrs]
                  exact restrictedCovector_restrictsTo K M W.1 k r hr) X
      | negative =>
          refine ⟨.hyperplane r, fun W => ?_⟩
          cases hm : data.covectorMarker W with
          | none =>
              have hform : (data.trivialization W).form = .one := by
                apply eq_one_of_canonicalMarkers_none K
                · exact hpnone W
                · exact hm
                · exact hpol W
              rw [hform]
              funext X
              exact restrictsTo_hyperplane_of_le K M W.1 r
                ((hrecover W).1.1 hm) X
          | some s =>
              obtain ⟨hr, hrs⟩ := (hrecover W).2 s hm
              have hform : (data.trivialization W).form = .hyperplane s := by
                have hp := hpnone W
                have hq := hpol W
                change TrivialForm.canonicalPointMarker K W.1
                  (data.trivialization W).form = none at hp
                change TrivialForm.canonicalCovectorMarker K W.1
                  (data.trivialization W).form = some s at hm
                change TrivialForm.polarity K W.1
                  (data.trivialization W).form = .negative at hq
                cases h : (data.trivialization W).form <;>
                  simp_all [TrivialForm.canonicalPointMarker,
                    TrivialForm.canonicalCovectorMarker, TrivialForm.polarity]
              rw [hform]
              funext X
              exact restrictsTo_hyperplane_of_covectorRestriction K M W.1 r s
                (by
                  rw [← hrs]
                  exact restrictedCovector_restrictsTo K M W.1 k r hr) X

end RestrictionTable

end GrassmannDegreeOne
