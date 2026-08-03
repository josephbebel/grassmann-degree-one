import GrassmannDegreeOne.ProjectiveRamseyFromAffine
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The pigeonhole step in projective Ramsey

This file completes the finite step from a layered projective configuration to
a monochromatic projective subspace.  No Ramsey recursion occurs here: among
`r * m` layers, strong pigeonhole selects `m` layers of one color.  Their
vectors span the required subspace.  A nonzero vector in that span is expanded
in the selected vectors, extended by zero to all layers, and normalized at the
least nonzero ambient coefficient.
-/

namespace GrassmannDegreeOne.ProjectiveRamseyFromAffine

open scoped BigOperators LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽] [Finite 𝔽]

/-- Among `r * m` indices colored with `r > 0` colors, one color contains an
embedded copy of `Fin m`. -/
theorem exists_monochromatic_embedding {r m : ℕ} (hr : 0 < r)
    (layerColor : Fin (r * m) → Fin r) :
    ∃ (a : Fin r) (e : Fin m ↪ Fin (r * m)), ∀ k, layerColor (e k) = a := by
  let i₀ : Fin r := ⟨0, hr⟩
  letI : Nonempty (Fin r) := ⟨i₀⟩
  have hcard : Fintype.card (Fin r) * m ≤ Fintype.card (Fin (r * m)) := by
    simp
  obtain ⟨a, ha⟩ :=
    Fintype.exists_le_card_fiber_of_mul_le_card (f := layerColor) hcard
  let fiber := {i : Fin (r * m) // layerColor i = a}
  have hfiber : m ≤ Fintype.card fiber := by
    have hcardFiber : Fintype.card fiber =
        (Finset.univ.filter fun i : Fin (r * m) ↦ layerColor i = a).card := by
      change Fintype.card {i : Fin (r * m) // layerColor i = a} =
        (Finset.univ.filter fun i : Fin (r * m) ↦ layerColor i = a).card
      exact Fintype.card_subtype fun i : Fin (r * m) => layerColor i = a
    rw [hcardFiber]
    exact ha
  let s : Fin m ↪ fiber :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hfiber))
  let e : Fin m ↪ Fin (r * m) :=
    ⟨fun k => (s k).1, fun _ _ h => s.injective (Subtype.ext h)⟩
  exact ⟨a, e, fun k => (s k).2⟩

/-- Extending coefficients along an embedding by a sum of coordinate
singletons commutes with the finite linear combination. -/
theorem linearCombination_sum_single {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {l m : ℕ} (v : Fin l → V) (e : Fin m ↪ Fin l) (c : Fin m → 𝔽) :
    linearCombination 𝔽 v (∑ k, Pi.single (e k) (c k)) =
      ∑ k, c k • v (e k) := by
  classical
  change Fintype.linearCombination 𝔽 v (∑ k, Pi.single (e k) (c k)) = _
  rw [map_sum]
  simp

/-- A nonzero coefficient of a coefficient vector built from embedded
coordinate singletons occurs at a selected index. -/
theorem mem_range_of_sum_single_ne_zero {l m : ℕ} (e : Fin m ↪ Fin l)
    (c : Fin m → 𝔽) (j : Fin l)
    (hj : (∑ k, Pi.single (M := fun _ : Fin l => 𝔽) (e k) (c k)) j ≠ 0) :
    ∃ k, e k = j := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hj
  simp [hnone]

/-- The finite pigeonhole and normalization implication for fixed `r` and
`m`. -/
theorem hasMonochromaticSubspace_of_layered {r m : ℕ} (hr : 0 < r)
    (hLayered : LayeredStatement 𝔽 (Fin r)) :
    ∃ n : ℕ, ∀ color : Projectivization 𝔽 (Fin n → 𝔽) → Fin r,
      ProjectiveRamsey.HasMonochromaticSubspace 𝔽 (m := m) color := by
  classical
  obtain ⟨n, hn⟩ := hLayered (r * m)
  refine ⟨n, fun color => ?_⟩
  obtain ⟨v, layerColor, hv⟩ := hn color
  obtain ⟨a₀, e, heColor⟩ := exists_monochromatic_embedding (r := r) (m := m)
    hr layerColor
  let w : Fin m → (Fin n → 𝔽) := fun k => v (e k)
  have hw : LinearIndependent 𝔽 w := hv.1.comp e e.injective
  let W : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range w)
  refine ⟨W, ?_, a₀, ?_⟩
  · simpa [W] using finrank_span_eq_card hw
  · intro p hp
    have hrep : p.rep ∈ W := by
      apply hp
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self p.rep
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun 𝔽).mp (show p.rep ∈
        Submodule.span 𝔽 (Set.range w) from hrep)
    let A : Fin (r * m) → 𝔽 := ∑ k, Pi.single (e k) (c k)
    have hAcomb : linearCombination 𝔽 v A = p.rep := by
      rw [show A = ∑ k, Pi.single (e k) (c k) from rfl,
        linearCombination_sum_single]
      exact hc
    let support : Finset (Fin (r * m)) := Finset.univ.filter fun j => A j ≠ 0
    have hsupport : support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hAzero : A = 0 := by
        funext j
        have hj : j ∉ support := by simp [hempty]
        simpa [support] using hj
      apply p.rep_nonzero
      rw [← hAcomb, hAzero]
      simp [linearCombination]
    let i : Fin (r * m) := support.min' hsupport
    have hiSupport : i ∈ support := support.min'_mem hsupport
    have hiA : A i ≠ 0 := (Finset.mem_filter.mp hiSupport).2
    have hbeforeA : ∀ j, j < i → A j = 0 := by
      intro j hj
      by_contra hjA
      have hjSupport : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
      have hij : i ≤ j := support.min'_le j hjSupport
      exact (not_le_of_gt hj) hij
    obtain ⟨k₀, hk₀⟩ := mem_range_of_sum_single_ne_zero 𝔽 e c i (by
      simpa [A] using hiA)
    have hiColor : layerColor i = a₀ := by
      rw [← hk₀]
      exact heColor k₀
    let B : Fin (r * m) → 𝔽 := fun j => (A i)⁻¹ * A j
    have hbeforeB : ∀ j, j < i → B j = 0 := by
      intro j hj
      simp [B, hbeforeA j hj]
    have hiB : B i = 1 := by
      simp [B, hiA]
    have hBcomb : linearCombination 𝔽 v B = (A i)⁻¹ • p.rep := by
      calc
        linearCombination 𝔽 v B =
            (A i)⁻¹ • linearCombination 𝔽 v A := by
          simp [B, linearCombination, Finset.smul_sum, smul_smul]
        _ = (A i)⁻¹ • p.rep := by rw [hAcomb]
    have hBne := linearCombination_ne_zero 𝔽 hv.1 i B hiB
    have hprojective :
        Projectivization.mk 𝔽 (linearCombination 𝔽 v B) hBne = p := by
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' 𝔽 _ _ hBne p.rep_nonzero).2
      exact ⟨(A i)⁻¹, hBcomb.symm⟩
    rw [← hprojective]
    exact (IsLayered.color_normalizedCombination 𝔽 hv i B hbeforeB hiB).trans hiColor

/-- If layered configurations exist for every positive number of colors, then
the projective Ramsey statement follows. -/
theorem projectiveRamsey_of_layered
    (hLayered : ∀ r : ℕ, 0 < r → LayeredStatement 𝔽 (Fin r)) :
    ProjectiveRamsey.Statement 𝔽 := by
  intro r m hr
  exact hasMonochromaticSubspace_of_layered 𝔽 hr (hLayered r hr)

/-- The layered construction from affine Ramsey implies projective Ramsey. -/
theorem projectiveRamsey : ProjectiveRamsey.Statement 𝔽 := by
  apply projectiveRamsey_of_layered
  intro r _
  exact layeredStatement 𝔽 (Fin r)

end GrassmannDegreeOne.ProjectiveRamseyFromAffine
