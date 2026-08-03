import GrassmannDegreeOne.AffineRamseyTransport

/-!
# Refining finitely many affine coefficient layers

This module isolates the induction step used when affine Ramsey is applied
repeatedly for several nonzero scalars `α`.  A current reference chart is an
injective linear map `E : X → U`, and the layer indexed by `α` is the affine
set `E(X) + α u`.  If previously treated layers are monochromatic, applying
affine Ramsey to one new layer gives `x ↦ b + L x`.  Replacing

* `E` by `E ∘ L`, and
* `u` by `u + α⁻¹ E(b)`

makes the new layer monochromatic while preserving all earlier ones.  This is
the compatibility calculation at the heart of the finite induction in the
coefficient-isolation argument.
-/

namespace GrassmannDegreeOne

open Function

universe uK uU

variable (K : Type uK) [Field K] [Finite K]
variable {κ X U : Type*}
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup U] [Module K U]

/-- The affine layer `E(X) + α u` is monochromatic. -/
def IsMonochromaticLayer (color : U → κ) (E : X →ₗ[K] U)
    (u : U) (α : K) : Prop :=
  ∃ layerColor : κ, ∀ x : X, color (E x + α • u) = layerColor

/-- One affine-Ramsey step preserves all previously monochromatic layers.

The output chart has the requested dimension `r`.  The external vector stays
outside the refined chart, an invariant needed to keep the projective affine
chart nondegenerate in subsequent applications. -/
theorem exists_refined_monochromatic_layers
    (κ : Type*) [Finite κ] (r : ℕ) :
    ∃ n : ℕ,
      ∀ (X : Type uK) (U : Type uU)
        [AddCommGroup X] [Module K X] [FiniteDimensional K X]
        [AddCommGroup U] [Module K U]
        (color : U → κ) (E : X →ₗ[K] U) (u : U)
        (A : Set K) (α : K),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        α ≠ 0 →
        (∀ a ∈ A, IsMonochromaticLayer K color E u a) →
        ∃ (L : (Fin r → K) →ₗ[K] X) (u' : U),
          Function.Injective L ∧
          u' ∉ LinearMap.range (E.comp L) ∧
          ∀ a, a = α ∨ a ∈ A →
            IsMonochromaticLayer K color (E.comp L) u' a := by
  obtain ⟨n, hn⟩ :=
    exists_monochromatic_affine_embedding_in_finiteDimensional K κ (Fin r)
  refine ⟨n, ?_⟩
  intro X U _ _ _ _ _ color E u A α hnX hE hu hα hA
  let newLayerColor : X → κ := fun x => color (E x + α • u)
  obtain ⟨b, L, c, hL, hmono⟩ := hn X hnX newLayerColor
  let u' : U := u + α⁻¹ • E b
  have hu' : u' ∉ LinearMap.range (E.comp L) := by
    rintro ⟨x, hx⟩
    apply hu
    refine ⟨L x - α⁻¹ • b, ?_⟩
    change E (L x - α⁻¹ • b) = u
    rw [E.map_sub, E.map_smul]
    change (E.comp L) x - α⁻¹ • E b = u
    rw [hx]
    simp [u']
  refine ⟨L, u', hL, hu', ?_⟩
  intro a ha
  rcases ha with rfl | ha
  · refine ⟨c, fun x => ?_⟩
    have hx := hmono x
    change newLayerColor (b + L x) = c at hx
    simpa [IsMonochromaticLayer, newLayerColor, u', LinearMap.comp_apply,
      map_add, smul_add, mul_smul, hα, add_assoc, add_comm,
      add_left_comm] using hx
  · obtain ⟨oldColor, hold⟩ := hA a ha
    refine ⟨oldColor, fun x => ?_⟩
    let y : X := L x + (a * α⁻¹) • b
    have hy := hold y
    simpa [IsMonochromaticLayer, y, u', LinearMap.comp_apply,
      map_add, map_smul, smul_add, mul_smul, add_assoc, add_comm,
      add_left_comm] using hy

/-- Iterating the refinement step over a finite list of nonzero scalars.

The theorem is relative to an arbitrary set `A` of layers which are already
monochromatic.  This strengthened induction hypothesis is what makes the
successor step reusable: every new affine-Ramsey restriction preserves `A`
as well as the earlier entries of `alphas`. -/
theorem exists_refinement_for_layerList
    (κ : Type*) [Finite κ] (r : ℕ) (alphas : List K) :
    ∃ n : ℕ,
      ∀ (X : Type uK) (U : Type uU)
        [AddCommGroup X] [Module K X] [FiniteDimensional K X]
        [AddCommGroup U] [Module K U]
        (color : U → κ) (E : X →ₗ[K] U) (u : U) (A : Set K),
        n ≤ Module.finrank K X →
        Function.Injective E →
        u ∉ LinearMap.range E →
        (∀ a ∈ A, IsMonochromaticLayer K color E u a) →
        (∀ a ∈ alphas, a ≠ 0) →
        ∃ (E' : (Fin r → K) →ₗ[K] U) (u' : U),
          Function.Injective E' ∧
          u' ∉ LinearMap.range E' ∧
          ∀ a, a ∈ A ∨ a ∈ alphas →
            IsMonochromaticLayer K color E' u' a := by
  induction alphas with
  | nil =>
      refine ⟨r, ?_⟩
      intro X U _ _ _ _ _ color E u A hrX hE hu hA _
      obtain ⟨S, hS⟩ :=
        GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K X r hrX
      let e : (Fin r → K) ≃ₗ[K] S :=
        LinearEquiv.ofFinrankEq (Fin r → K) S (by
          rw [Module.finrank_fin_fun, hS])
      let L : (Fin r → K) →ₗ[K] X := S.subtype.comp e.toLinearMap
      let E' : (Fin r → K) →ₗ[K] U := E.comp L
      have hL : Function.Injective L :=
        S.injective_subtype.comp e.injective
      have hE' : Function.Injective E' := hE.comp hL
      have hu' : u ∉ LinearMap.range E' := by
        rintro ⟨x, hx⟩
        apply hu
        exact ⟨L x, hx⟩
      refine ⟨E', u, hE', hu', ?_⟩
      intro a ha
      rcases ha with ha | ha
      · obtain ⟨layerColor, hlayer⟩ := hA a ha
        exact ⟨layerColor, fun x => hlayer (L x)⟩
      · simp at ha
  | cons α tail ih =>
      obtain ⟨tailDimension, htail⟩ := ih
      obtain ⟨n, hn⟩ :=
        exists_refined_monochromatic_layers K κ tailDimension
      refine ⟨n, ?_⟩
      intro X U _ _ _ _ _ color E u A hnX hE hu hA hnonzero
      have hα : α ≠ 0 := hnonzero α (List.mem_cons_self)
      obtain ⟨L, u₁, hL, hu₁, hfirst⟩ :=
        hn X U color E u A α hnX hE hu hα hA
      let E₁ : (Fin tailDimension → K) →ₗ[K] U := E.comp L
      have hE₁ : Function.Injective E₁ := hE.comp hL
      have hA₁ : ∀ a ∈ Set.insert α A,
          IsMonochromaticLayer K color E₁ u₁ a := by
        intro a ha
        exact hfirst a (Set.mem_insert_iff.mp ha)
      have htailNonzero : ∀ a ∈ tail, a ≠ 0 := by
        intro a ha
        exact hnonzero a (List.mem_cons_of_mem α ha)
      have hdimension : tailDimension ≤
          Module.finrank K (Fin tailDimension → K) := by
        rw [Module.finrank_fin_fun]
      obtain ⟨E', u', hE', hu', hall⟩ :=
        htail (Fin tailDimension → K) U color E₁ u₁
          (Set.insert α A) hdimension hE₁ hu₁ hA₁ htailNonzero
      refine ⟨E', u', hE', hu', ?_⟩
      intro a ha
      apply hall a
      rcases ha with haA | haList
      · exact Or.inl (Set.mem_insert_iff.mpr (Or.inr haA))
      · rcases List.mem_cons.mp haList with rfl | haTail
        · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl rfl))
        · exact Or.inr haTail

end GrassmannDegreeOne
