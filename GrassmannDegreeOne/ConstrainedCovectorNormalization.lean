import GrassmannDegreeOne.CovectorRatioExtraction

/-! # Normalization on the nonzero-overlap constraint graph -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

private theorem zeroCovectorOverlap_symm
    (data : CoherentLocalClassification (n := n) K M f)
    (W W' : Grassmannian K M n) :
    ZeroCovectorOverlap K data W W' ↔ ZeroCovectorOverlap K data W' W := by
  constructor <;>
    intro h x hx hx' <;>
    simpa [and_comm] using h x hx' hx

/-- The constrained graph keeps exactly adjacent pairs whose common
restriction is not zero on both sides.  Omitted edges impose no scale
condition because exact functional compatibility there is automatic. -/
def constrainedCovectorGraph
    (data : CoherentLocalClassification (n := n) K M f) :
    SimpleGraph (Grassmannian K M n) where
  Adj W W' := GrassmannGraph.Adjacent K M W W' ∧
    ¬ZeroCovectorOverlap K data W W'
  symm := ⟨by
    intro W W' h
    exact ⟨(GrassmannGraph.adjacent_symm K M).symm W W' h.1,
      fun hz => h.2 ((zeroCovectorOverlap_symm K data W W').2 hz)⟩⟩
  loopless := ⟨by
    intro W h
    exact h.1.1 rfl⟩

/-- One scale per container, constrained only along nonzero-overlap edges. -/
structure ConstrainedCanonicalCovectorScaleNormalization
    (data : CoherentLocalClassification (n := n) K M f) where
  scale : Grassmannian K M n → Kˣ
  compatible : ∀ ⦃W W' : Grassmannian K M n⦄,
    (constrainedCovectorGraph K data).Adj W W' →
      ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
        (scale W : K) • canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
          (scale W' : K) • canonicalCovectorFunctional K data W' ⟨x, hxW'⟩

/-- Componentwise normalization on the constrained graph suffices for the
full adjacent normalization: every omitted edge is zero on both sides. -/
def ConstrainedCanonicalCovectorScaleNormalization.toAdjacentNormalization
    (data : CoherentLocalClassification (n := n) K M f)
    (F : ConstrainedCanonicalCovectorScaleNormalization K data) :
    AdjacentCanonicalCovectorScaleNormalization K data where
  scale := F.scale
  compatible := by
    intro W W' hWW' x hxW hxW'
    by_cases hzero : ZeroCovectorOverlap K data W W'
    · simp [(hzero x hxW hxW').1, (hzero x hxW hxW').2]
    · exact F.compatible ⟨hWW', hzero⟩ x hxW hxW'

end RestrictionTable

end GrassmannDegreeOne
