import GrassmannDegreeOne.AffineRamseyLayers

/-!
# The final zero-layer affine refinement

After all nonzero scalar layers have been made monochromatic, the paper uses
one final affine-Ramsey application on the zero layer.  Unlike the nonzero
steps, this step does not recenter the transverse vector.  Its affine base
point is retained, and the earlier nonzero layers stay monochromatic on the
linear span of the new direction and that base point.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K] [Finite K]

/-- The final affine refinement.  `E (b + L x)` is the homogeneous zero
layer, while `E (L x + β b) + α u` parametrizes the part of every previously
homogeneous nonzero layer needed by the two-line isolation argument. -/
theorem exists_zeroLayer_refinement
    (κ : Type*) [Finite κ] (r : ℕ) :
    ∃ n : ℕ,
      ∀ (X U : Type*)
        [AddCommGroup X] [Module K X] [FiniteDimensional K X]
        [AddCommGroup U] [Module K U]
        (color : U → κ) (E : X →ₗ[K] U) (u : U),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        (∀ α : K, α ≠ 0 → IsMonochromaticLayer K color E u α) →
        ∃ (b : X) (L : (Fin r → K) →ₗ[K] X),
          Function.Injective L ∧
          u ∉ LinearMap.range (E.comp L) ∧
          (∃ zeroColor : κ,
            ∀ x, color (E (b + L x)) = zeroColor) ∧
          ∀ α : K, α ≠ 0 →
            ∃ layerColor : κ,
              ∀ (x : Fin r → K) (β : K),
                color (E (L x + β • b) + α • u) = layerColor := by
  obtain ⟨n, hn⟩ :=
    exists_monochromatic_affine_embedding_in_finiteDimensional K κ (Fin r)
  refine ⟨n, ?_⟩
  intro X U _ _ _ _ _ color E u hnX hE hu hnonzero
  let zeroLayerColor : X → κ := fun x => color (E x)
  obtain ⟨b, L, c, hL, hzero⟩ := hn X hnX zeroLayerColor
  have huRefined : u ∉ LinearMap.range (E.comp L) := by
    rintro ⟨x, hx⟩
    apply hu
    exact ⟨L x, hx⟩
  refine ⟨b, L, hL, huRefined, ⟨c, ?_⟩, ?_⟩
  · intro x
    exact hzero x
  · intro α hα
    obtain ⟨layerColor, hlayer⟩ := hnonzero α hα
    refine ⟨layerColor, ?_⟩
    intro x β
    exact hlayer (L x + β • b)

end GrassmannDegreeOne
