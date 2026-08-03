import GrassmannDegreeOne.CovectorRatioExtraction

/-! # Elementary cycle identities for canonical covector ratios -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]
variable {k n : ℕ} {f : Grassmannian K M k → ℝ}

/-- The product around an oriented Grassmann triangle is one whenever its
three containers have a common vector on which the first raw local functional
is nonzero. -/
theorem canonicalCovectorEdgeRatios_triangle_product
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    {W₀ W₁ W₂ : Grassmannian K M n}
    (h01 : GrassmannGraph.Adjacent K M W₀ W₁)
    (h12 : GrassmannGraph.Adjacent K M W₁ W₂)
    (h20 : GrassmannGraph.Adjacent K M W₂ W₀)
    (x : M) (hx0 : x ∈ W₀.1) (hx1 : x ∈ W₁.1) (hx2 : x ∈ W₂.1)
    (hxne : canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ ≠ 0) :
    (canonicalCovectorEdgeRatios K data hcompat).ratio h01 *
      (canonicalCovectorEdgeRatios K data hcompat).ratio h12 *
      (canonicalCovectorEdgeRatios K data hcompat).ratio h20 = 1 := by
  let C := canonicalCovectorEdgeRatios K data hcompat
  let a := C.ratio h01
  let b := C.ratio h12
  let c := C.ratio h20
  have e01 := canonicalCovectorEdgeRatios_overlap K data hcompat h01 x hx0 hx1
  have e12 := canonicalCovectorEdgeRatios_overlap K data hcompat h12 x hx1 hx2
  have e20 := canonicalCovectorEdgeRatios_overlap K data hcompat h20 x hx2 hx0
  change canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
    (a : K) * canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ at e01
  change canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ =
    (b : K) * canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩ at e12
  change canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩ =
    (c : K) * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ at e20
  apply Units.ext
  apply (mul_right_cancel₀ hxne)
  change (((a : K) * (b : K)) * (c : K)) *
      canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
    1 * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩
  calc
    (((a : K) * (b : K)) * (c : K)) *
        canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
      (a : K) * ((b : K) * ((c : K) *
        canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩)) := by ring
    _ = (a : K) * ((b : K) *
        canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩) := by rw [← e20]
    _ = (a : K) * canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ := by rw [← e12]
    _ = canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ := by rw [← e01]
    _ = 1 * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ := by rw [one_mul]

/-- The analogous product-one identity around an oriented square. -/
theorem canonicalCovectorEdgeRatios_square_product
    (data : CoherentLocalClassification (n := n) K M f)
    (hcompat : AdjacentCanonicalCovectorProjectiveCompatibility K data)
    {W₀ W₁ W₂ W₃ : Grassmannian K M n}
    (h01 : GrassmannGraph.Adjacent K M W₀ W₁)
    (h12 : GrassmannGraph.Adjacent K M W₁ W₂)
    (h23 : GrassmannGraph.Adjacent K M W₂ W₃)
    (h30 : GrassmannGraph.Adjacent K M W₃ W₀)
    (x : M) (hx0 : x ∈ W₀.1) (hx1 : x ∈ W₁.1)
    (hx2 : x ∈ W₂.1) (hx3 : x ∈ W₃.1)
    (hxne : canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ ≠ 0) :
    (canonicalCovectorEdgeRatios K data hcompat).ratio h01 *
      (canonicalCovectorEdgeRatios K data hcompat).ratio h12 *
      (canonicalCovectorEdgeRatios K data hcompat).ratio h23 *
      (canonicalCovectorEdgeRatios K data hcompat).ratio h30 = 1 := by
  let C := canonicalCovectorEdgeRatios K data hcompat
  let a := C.ratio h01
  let b := C.ratio h12
  let c := C.ratio h23
  let d := C.ratio h30
  have e01 := canonicalCovectorEdgeRatios_overlap K data hcompat h01 x hx0 hx1
  have e12 := canonicalCovectorEdgeRatios_overlap K data hcompat h12 x hx1 hx2
  have e23 := canonicalCovectorEdgeRatios_overlap K data hcompat h23 x hx2 hx3
  have e30 := canonicalCovectorEdgeRatios_overlap K data hcompat h30 x hx3 hx0
  change canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
    (a : K) * canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ at e01
  change canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ =
    (b : K) * canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩ at e12
  change canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩ =
    (c : K) * canonicalCovectorFunctional K data W₃ ⟨x, hx3⟩ at e23
  change canonicalCovectorFunctional K data W₃ ⟨x, hx3⟩ =
    (d : K) * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ at e30
  apply Units.ext
  apply (mul_right_cancel₀ hxne)
  change ((((a : K) * (b : K)) * (c : K)) * (d : K)) *
      canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
    1 * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩
  calc
    ((((a : K) * (b : K)) * (c : K)) * (d : K)) *
        canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ =
      (a : K) * ((b : K) * ((c : K) * ((d : K) *
        canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩))) := by ring
    _ = (a : K) * ((b : K) * ((c : K) *
        canonicalCovectorFunctional K data W₃ ⟨x, hx3⟩)) := by rw [← e30]
    _ = (a : K) * ((b : K) *
        canonicalCovectorFunctional K data W₂ ⟨x, hx2⟩) := by rw [← e23]
    _ = (a : K) * canonicalCovectorFunctional K data W₁ ⟨x, hx1⟩ := by rw [← e12]
    _ = canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ := by rw [← e01]
    _ = 1 * canonicalCovectorFunctional K data W₀ ⟨x, hx0⟩ := by rw [one_mul]

end RestrictionTable

end GrassmannDegreeOne
