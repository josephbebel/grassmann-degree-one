import GrassmannDegreeOne.AffineRamsey
import GrassmannDegreeOne.ProjectiveRamsey

/-!
# From affine Ramsey to projective point Ramsey

This file records the layered configuration which is the clean intermediate
statement in the reduction from `affineRamsey` to projective point Ramsey.

Starting with a projective coloring, one affine-Ramsey step colors a hyperplane
`W` by `w ↦ color ⟨p + w⟩`, where `p ∉ W`.  If `b + D` is monochromatic, set
`v = p + b` and recurse in `D`.  After `l` steps this gives linearly independent
vectors `v 0, ..., v (l-1)` such that every projective point represented by

`v i + ∑ j > i, a j • v j`

has the color assigned to layer `i`.

For `l = r * m`, the pigeonhole principle supplies `m` layers of one color.
Their span is monochromatic: normalize a nonzero vector at the least selected
index having nonzero coefficient, and apply the corresponding layer property.
-/

namespace GrassmannDegreeOne.ProjectiveRamseyFromAffine

open scoped BigOperators LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽] [Finite 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- The finite linear combination used to state the layer property. -/
def linearCombination {l : ℕ} (v : Fin l → V) (a : Fin l → 𝔽) : V :=
  ∑ j, a j • v j

/-- A layered projective configuration.

The condition `j < i → a j = 0` says that `i` is the first possibly nonzero
layer, and `a i = 1` is the projective normalization.  The explicit nonzero
proof in `monochromatic` avoids baking a proof term obtained from linear
independence into the definition. -/
def IsLayered {κ : Type*} {l : ℕ}
    (color : Projectivization 𝔽 V → κ)
    (v : Fin l → V) (layerColor : Fin l → κ) : Prop :=
  LinearIndependent 𝔽 v ∧
    ∀ (i : Fin l) (a : Fin l → 𝔽),
      (∀ j, j < i → a j = 0) → a i = 1 →
      ∀ hne : linearCombination 𝔽 v a ≠ 0,
        color (Projectivization.mk 𝔽 (linearCombination 𝔽 v a) hne) =
          layerColor i

/-- A normalized combination of linearly independent layer vectors is
nonzero. -/
theorem linearCombination_ne_zero {l : ℕ} {v : Fin l → V}
    (hv : LinearIndependent 𝔽 v) (i : Fin l) (a : Fin l → 𝔽)
    (hai : a i = 1) : linearCombination 𝔽 v a ≠ 0 := by
  intro hzero
  have hai0 : a i = 0 :=
    Fintype.linearIndependent_iff.mp hv a hzero i
  exact one_ne_zero (hai.symm.trans hai0)

/-- Convenient elimination form of `IsLayered`: linear independence supplies
the nonzero proof required by `Projectivization.mk`. -/
theorem IsLayered.color_normalizedCombination {κ : Type*} {l : ℕ}
    {color : Projectivization 𝔽 V → κ} {v : Fin l → V}
    {layerColor : Fin l → κ} (h : IsLayered 𝔽 color v layerColor)
    (i : Fin l) (a : Fin l → 𝔽)
    (hbefore : ∀ j, j < i → a j = 0) (hai : a i = 1) :
    color (Projectivization.mk 𝔽 (linearCombination 𝔽 v a)
      (linearCombination_ne_zero 𝔽 h.1 i a hai)) = layerColor i :=
  h.2 i a hbefore hai _

/-- The exact strengthened Ramsey statement produced by iterating the affine
Ramsey theorem.  Proving this statement is the recursive part of the
affine-to-projective reduction; the ambient dimension is allowed to depend on
the number of layers. -/
def LayeredStatement (κ : Type*) [Finite κ] : Prop :=
  ∀ l : ℕ, ∃ n : ℕ,
    ∀ color : Projectivization 𝔽 (Fin n → 𝔽) → κ,
      ∃ (v : Fin l → (Fin n → 𝔽)) (layerColor : Fin l → κ),
        IsLayered 𝔽 color v layerColor

/-!
The proof of `LayeredStatement` should use
`exists_monochromatic_affine_embedding`, rather than converting the returned
affine subspace to coordinates after the fact.  In the successor step choose
an ambient coordinate decomposition `𝔽 ⊕ (Fin n → 𝔽)`.  For its first basis
vector `p`, apply affine Ramsey to

`w ↦ color (Projectivization.mk 𝔽 (p + w) ...)`.

If the resulting embedding is `x ↦ b + L x`, the new first layer vector is
`p + b`; map the recursively obtained later layer vectors through `L` and the
hyperplane inclusion.  Projection to the first coordinate proves linear
independence, and affine monochromaticity proves the new layer equation.

After this recursion, the remaining implication to
`ProjectiveRamsey.Statement` is finite pigeonhole plus the least-nonzero-
coefficient normalization described in the module docstring.
-/

end GrassmannDegreeOne.ProjectiveRamseyFromAffine
