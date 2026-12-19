import GrassmannDegreeOne.CorrectedCovectorMarkerGluing

/-! # Extracting edge ratios from projective overlap compatibility -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

def ZeroCovectorOverlap
    (data : CoherentLocalClassification (n := n) K M f)
    (W W' : Grassmannian K M n) : Prop :=
  ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
    canonicalCovectorFunctional K data W ⟨x, hxW⟩ = 0 ∧
      canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ = 0

def CovectorOverlapRatio
    (data : CoherentLocalClassification (n := n) K M f)
    (W W' : Grassmannian K M n) (a : Kˣ) : Prop :=
  ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
    canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
      (a : K) • canonicalCovectorFunctional K data W' ⟨x, hxW'⟩

def NonzeroCovectorOverlap
    (data : CoherentLocalClassification (n := n) K M f)
    (W W' : Grassmannian K M n) : Prop :=
    ∃ (x : M) (_hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
    canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ ≠ 0

/-- Pairwise input supplied by common-intersection marker uniqueness: an
adjacent overlap is either zero on both sides, or the two raw functional
restrictions are projectively proportional. -/
def AdjacentCanonicalCovectorProjectiveCompatibility
    (data : CoherentLocalClassification (n := n) K M f) : Prop :=
  ∀ ⦃W W' : Grassmannian K M n⦄,
    GrassmannGraph.Adjacent K M W W' →
      ZeroCovectorOverlap K data W W' ∨
        ∃ a : Kˣ, CovectorOverlapRatio K data W W' a

/-- Extract an oriented edge ratio, assigning the neutral ratio to a
zero/zero overlap. -/
noncomputable def canonicalCovectorEdgeRatios
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data) :
    GrassmannDegreeOne.SimpleGraph.EdgeRatios
      (GrassmannGraph.graph K M n) Kˣ := by
  classical
  exact { ratio := fun {W W'} hWW' =>
    if hzero : ZeroCovectorOverlap K data W W' then 1
    else Classical.choose ((hcompat hWW').resolve_left hzero) }

/-- The extracted ratio has the required overlap equation. -/
theorem canonicalCovectorEdgeRatios_overlap
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    ⦃W W' : Grassmannian K M n⦄
    (hWW' : GrassmannGraph.Adjacent K M W W') :
    CovectorOverlapRatio K data W W'
      ((canonicalCovectorEdgeRatios K data hcompat).ratio hWW') := by
  classical
  by_cases hzero : ZeroCovectorOverlap K data W W'
  · intro x hxW hxW'
    simp [canonicalCovectorEdgeRatios, hzero,
      (hzero x hxW hxW').1, (hzero x hxW hxW').2]
  · simpa [canonicalCovectorEdgeRatios, hzero] using
      Classical.choose_spec ((hcompat hWW').resolve_left hzero)

/-- Zero/zero overlaps are assigned ratio one. -/
theorem canonicalCovectorEdgeRatios_eq_one_of_zero
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    ⦃W W' : Grassmannian K M n⦄
    (hWW' : GrassmannGraph.Adjacent K M W W')
    (hzero : ZeroCovectorOverlap K data W W') :
    (canonicalCovectorEdgeRatios K data hcompat).ratio hWW' = 1 := by
  classical
  simp [canonicalCovectorEdgeRatios, hzero]

/-- On a nonzero overlap, reversing an edge inverts its extracted ratio. -/
theorem canonicalCovectorEdgeRatios_reverse
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    ⦃W W' : Grassmannian K M n⦄
    (hWW' : GrassmannGraph.Adjacent K M W W')
    (hnonzero : NonzeroCovectorOverlap K data W W') :
    (canonicalCovectorEdgeRatios K data hcompat).ratio
        ((GrassmannGraph.adjacent_symm K M).symm W W' hWW') =
      ((canonicalCovectorEdgeRatios K data hcompat).ratio hWW')⁻¹ := by
  let a := (canonicalCovectorEdgeRatios K data hcompat).ratio hWW'
  let hrev := (GrassmannGraph.adjacent_symm K M).symm W W' hWW'
  let b := (canonicalCovectorEdgeRatios K data hcompat).ratio hrev
  obtain ⟨x, hxW, hxW', hy⟩ := hnonzero
  have hab := canonicalCovectorEdgeRatios_overlap K data hcompat hWW' x hxW hxW'
  have hba := canonicalCovectorEdgeRatios_overlap K data hcompat hrev x hxW' hxW
  change canonicalCovectorFunctional K data W ⟨x, hxW⟩ =
    (a : K) * canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ at hab
  change canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ =
    (b : K) * canonicalCovectorFunctional K data W ⟨x, hxW⟩ at hba
  have hprod : (b : K) * (a : K) = 1 := by
    apply (mul_right_cancel₀ hy)
    calc
      ((b : K) * (a : K)) *
          canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ =
          (b : K) * ((a : K) *
            canonicalCovectorFunctional K data W' ⟨x, hxW'⟩) := by
        rw [mul_assoc]
      _ = (b : K) * canonicalCovectorFunctional K data W ⟨x, hxW⟩ := by
        rw [← hab]
      _ = canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ := hba.symm
      _ = 1 * canonicalCovectorFunctional K data W' ⟨x, hxW'⟩ := by rw [one_mul]
  have hprodU : b * a = 1 := Units.ext hprod
  change b = a⁻¹
  calc
    b = b * 1 := by rw [mul_one]
    _ = b * (a * a⁻¹) := by rw [mul_inv_cancel]
    _ = (b * a) * a⁻¹ := by rw [mul_assoc]
    _ = a⁻¹ := by rw [hprodU, one_mul]

end RestrictionTable

end GrassmannDegreeOne
