import GrassmannDegreeOne.AffineRamsey
import GrassmannDegreeOne.ProjectiveRamsey
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi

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

/-! ## The recursive affine construction -/

/-- Include a coordinate space as the tail hyperplane of the space with one
additional coordinate. -/
def tailInclusion (n : ℕ) :
    (Fin n → 𝔽) →ₗ[𝔽] (Fin (n + 1) → 𝔽) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp]
theorem tailInclusion_apply (n : ℕ) (x : Fin n → 𝔽) :
    tailInclusion 𝔽 n x = Fin.cons 0 x := rfl

theorem tailInclusion_injective (n : ℕ) :
    Function.Injective (tailInclusion 𝔽 n) := by
  intro x y hxy
  funext i
  have := congrFun hxy i.succ
  simpa using this

/-- A vector whose head coordinate is one is nonzero. -/
theorem cons_one_ne_zero {n : ℕ} (x : Fin n → 𝔽) :
    (Fin.cons 1 x : Fin (n + 1) → 𝔽) ≠ 0 := by
  intro hx
  have := congrFun hx (0 : Fin (n + 1))
  simpa using this

/-- Split a combination of a `Fin.cons` family into its head and tail. -/
theorem linearCombination_fin_cons {l : ℕ} (x : V) (v : Fin l → V)
    (a : Fin (l + 1) → 𝔽) :
    linearCombination 𝔽 (Fin.cons x v) a =
      a 0 • x + linearCombination 𝔽 v (fun i => a i.succ) := by
  simp [linearCombination, Fin.sum_univ_succ]

/-- Linear maps commute with the finite combinations used by `IsLayered`. -/
theorem linearCombination_map {l : ℕ} {V' : Type*}
    [AddCommGroup V'] [Module 𝔽 V'] (E : V →ₗ[𝔽] V')
    (v : Fin l → V) (a : Fin l → 𝔽) :
    linearCombination 𝔽 (fun i => E (v i)) a =
      E (linearCombination 𝔽 v a) := by
  simp [linearCombination]

/-- Iterating the affine embedding theorem produces arbitrarily many ordered
monochromatic layers. -/
theorem layeredStatement (κ : Type*) [Finite κ] :
    LayeredStatement 𝔽 κ := by
  intro l
  induction l with
  | zero =>
      refine ⟨0, fun color => ?_⟩
      refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      refine ⟨linearIndependent_empty_type, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ l ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨N, hN⟩ :=
        exists_monochromatic_affine_embedding 𝔽 κ (Fin n)
      refine ⟨N + 1, fun color => ?_⟩
      let affineColor : (Fin N → 𝔽) → κ := fun w =>
        color (Projectivization.mk 𝔽 (Fin.cons 1 w) (cons_one_ne_zero 𝔽 w))
      obtain ⟨b, L, c, hL, hmono⟩ := hN affineColor
      let E : (Fin n → 𝔽) →ₗ[𝔽] (Fin (N + 1) → 𝔽) :=
        (tailInclusion 𝔽 N).comp L
      have hE : Function.Injective E :=
        (tailInclusion_injective 𝔽 N).comp hL
      let recursiveColor : Projectivization 𝔽 (Fin n → 𝔽) → κ :=
        fun p => color (Projectivization.map E hE p)
      obtain ⟨u, uc, hu⟩ := hn recursiveColor
      let head : Fin (N + 1) → 𝔽 := Fin.cons 1 b
      let v : Fin (l + 1) → (Fin (N + 1) → 𝔽) :=
        Fin.cons head (fun i => E (u i))
      let layerColor : Fin (l + 1) → κ := Fin.cons c uc
      refine ⟨v, layerColor, ?_, ?_⟩
      · have htail : LinearIndependent 𝔽 (fun i => E (u i)) :=
          hu.1.map' E (LinearMap.ker_eq_bot.mpr hE)
        apply htail.fin_cons
        intro hhead
        have hspan_le :
            Submodule.span 𝔽 (Set.range fun i => E (u i)) ≤
              LinearMap.ker (LinearMap.proj (R := 𝔽) (0 : Fin (N + 1))) := by
          apply Submodule.span_le.2
          rintro y ⟨i, rfl⟩
          simp [E, tailInclusion]
        have hheadKer := hspan_le hhead
        change head 0 = 0 at hheadKer
        have hone : (1 : 𝔽) = 0 := by
          simpa [head] using hheadKer
        exact (one_ne_zero : (1 : 𝔽) ≠ 0) hone
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro a hbefore hai hne
          let x : Fin n → 𝔽 :=
            linearCombination 𝔽 u (fun j => a j.succ)
          have hcomb :
              linearCombination 𝔽 v a = Fin.cons 1 (b + L x) := by
            rw [show v = Fin.cons head (fun i => E (u i)) from rfl,
              linearCombination_fin_cons]
            rw [hai, one_smul, linearCombination_map]
            change
              (Fin.cons 1 b : Fin (N + 1) → 𝔽) +
                  (Fin.cons 0 (L x) : Fin (N + 1) → 𝔽) =
                (Fin.cons 1 (b + L x) : Fin (N + 1) → 𝔽)
            funext j
            refine Fin.cases ?_ (fun j' => ?_) j <;> simp
          have hpoint :
              Projectivization.mk 𝔽 (linearCombination 𝔽 v a) hne =
                Projectivization.mk 𝔽 (Fin.cons 1 (b + L x))
                  (cons_one_ne_zero 𝔽 (b + L x)) := by
            apply (Projectivization.mk_eq_mk_iff' 𝔽 _ _ _ _).2
            exact ⟨1, by simpa [hcomb]⟩
          rw [hpoint]
          simpa [affineColor, layerColor] using hmono x
        · intro a hbefore hai hne
          have ha0 : a 0 = 0 := hbefore 0 i'.succ_pos
          let atail : Fin l → 𝔽 := fun j => a j.succ
          have hbefore' : ∀ j, j < i' → atail j = 0 := by
            intro j hj
            exact hbefore j.succ (Fin.succ_lt_succ_iff.mpr hj)
          have hai' : atail i' = 1 := hai
          let x : Fin n → 𝔽 := linearCombination 𝔽 u atail
          have hx : x ≠ 0 :=
            linearCombination_ne_zero 𝔽 hu.1 i' atail hai'
          have hrec := hu.2 i' atail hbefore' hai' hx
          have hcomb : linearCombination 𝔽 v a = E x := by
            rw [show v = Fin.cons head (fun i => E (u i)) from rfl,
              linearCombination_fin_cons, ha0, zero_smul, zero_add,
              linearCombination_map]
          have hEx : E x ≠ 0 := E.map_zero ▸ hE.ne hx
          have hpoint :
              Projectivization.mk 𝔽 (linearCombination 𝔽 v a) hne =
                Projectivization.mk 𝔽 (E x) hEx := by
            apply (Projectivization.mk_eq_mk_iff' 𝔽 _ _ _ _).2
            exact ⟨1, by simpa [hcomb]⟩
          rw [hpoint]
          simpa [recursiveColor, layerColor, Projectivization.map_mk] using hrec

/-!
The proof above uses `exists_monochromatic_affine_embedding`, rather than
converting the returned affine subspace to coordinates after the fact.  In the
successor step it uses the ambient coordinate decomposition
`𝔽 ⊕ (Fin n → 𝔽)`.  For its first basis vector `p`, it applies affine Ramsey to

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
