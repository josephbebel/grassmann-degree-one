import GrassmannDegreeOne.CounterexampleFinite
import GrassmannDegreeOne.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace GrassmannDegreeOne.Counterexample

/-! ## Bridge to the intrinsic Grassmannian model

The definitions below live on mathlib's actual projectivization and on the
`Grassmannian` from `Basic`.  The one remaining finite-geometry step is isolated
as `IntrinsicValueBridge`: it says that the intrinsic sum on a two-subspace is
the four-term sum computed from any suitable line basis.
-/

open scoped LinearAlgebra.Projectivization

noncomputable section

local instance : Fintype (Point F3 Vec) := Fintype.ofFinite (Point F3 Vec)

/-- The intrinsic two-subspace spanned by an executable line basis. -/
def lineOfBasis (u v : Vec) (h : Independent u v) : Grassmannian F3 Vec 2 :=
  ⟨Submodule.span F3 ({u, v} : Set Vec), by
    have hrange : Set.range ![v, u] = ({u, v} : Set Vec) := by
      ext x
      simp [Fin.exists_fin_two, or_comm]
    rw [← hrange]
    simpa using finrank_span_eq_card h.linearIndependent⟩

/-- The rational coefficient, descended from nonzero vectors to projective
points. -/
def projectiveCoefficient : Point F3 Vec → ℚ :=
  Projectivization.lift (fun v ↦ coefficient v.1) (by
    intro a b t h
    have ht : t ≠ 0 := by
      intro ht
      apply a.2
      rw [h, ht, zero_smul]
    change coefficient (a : Vec) = coefficient (b : Vec)
    rw [h]
    exact coefficient_smul t b ht)

@[simp]
theorem projectiveCoefficient_mk (v : Vec) (hv : v ≠ 0) :
    projectiveCoefficient (Projectivization.mk F3 v hv) = coefficient v :=
  rfl

/-- Every intrinsic two-subspace has an ordered independent basis whose span is
the given subspace. -/
theorem exists_independent_span_eq (W : Grassmannian F3 Vec 2) :
    ∃ u v : Vec, Independent u v ∧
      W.1 = Submodule.span F3 ({u, v} : Set Vec) := by
  let b : Module.Basis (Fin 2) F3 W.1 := Module.finBasisOfFinrankEq F3 W.1 W.2
  let u : Vec := (b 0 : W.1).1
  let v : Vec := (b 1 : W.1).1
  have hind : Independent u v := by
    refine ⟨?_, ?_, ?_⟩
    · intro hu
      exact b.ne_zero 0 (Subtype.ext hu)
    · intro hv
      exact b.ne_zero 1 (Subtype.ext hv)
    · intro a hva
      have hva' : b 1 = a • b 0 := by
        apply Subtype.ext
        exact hva
      have hc := congrArg (fun x : W.1 ↦ b.repr x 1) hva'
      have : (1 : F3) = 0 := by simpa using hc
      exact one_ne_zero this
  refine ⟨u, v, hind, ?_⟩
  ext x
  constructor
  · intro hx
    let xW : W.1 := ⟨x, hx⟩
    apply Submodule.mem_span_pair.mpr
    refine ⟨b.repr xW 0, b.repr xW 1, ?_⟩
    have hb := congrArg Subtype.val (b.sum_repr xW)
    simpa [u, v, Fin.sum_univ_two] using hb
  · intro hx
    rcases Submodule.mem_span_pair.mp hx with ⟨a, c, hac⟩
    rw [← hac]
    exact W.1.add_mem (W.1.smul_mem a (b 0).2) (W.1.smul_mem c (b 1).2)

/-- Intrinsic incidence with the span of an independent pair is exactly
membership in the four expected projective points.  This formulation avoids any
dependence on the enumeration order chosen by `Fintype.ofFinite`. -/
theorem mem_span_pair_iff_four_points (u v : Vec) (h : Independent u v)
    (p : Point F3 Vec) :
    p.submodule ≤ Submodule.span F3 ({u, v} : Set Vec) ↔
      p = Projectivization.mk F3 u h.left_ne ∨
      p = Projectivization.mk F3 v h.right_ne ∨
      p = Projectivization.mk F3 (u + v) h.add_ne ∨
      p = Projectivization.mk F3 (u - v) h.sub_ne := by
  constructor
  · intro hp
    have hrep : p.rep ∈ Submodule.span F3 ({u, v} : Set Vec) := by
      apply hp
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self p.rep
    rcases (Submodule.mem_span_pair.mp hrep) with ⟨a, b, hab⟩
    have hab0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply p.rep_nonzero
      simpa [hn.1, hn.2] using hab.symm
    rcases f3_coefficient_pair_classes a b hab0 with hcase | hcase | hcase | hcase
    · rcases hcase with ⟨t, ht, ha, hb⟩
      subst a; subst b
      left
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' F3 _ _ p.rep_nonzero h.left_ne).2
      exact ⟨t, by simpa using hab⟩
    · rcases hcase with ⟨t, ht, ha, hb⟩
      subst a; subst b
      right; left
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' F3 _ _ p.rep_nonzero h.right_ne).2
      exact ⟨t, by simpa using hab⟩
    · rcases hcase with ⟨t, ht, ha, hb⟩
      subst a; subst b
      right; right; left
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' F3 _ _ p.rep_nonzero h.add_ne).2
      exact ⟨t, by simpa [smul_add] using hab⟩
    · rcases hcase with ⟨t, ht, ha, hb⟩
      subst a; subst b
      right; right; right
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' F3 _ _ p.rep_nonzero h.sub_ne).2
      exact ⟨t, by simpa [smul_sub, sub_eq_add_neg] using hab⟩
  · intro hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [Projectivization.submodule_mk]
      exact Submodule.span_mono (by simp)
    · rw [Projectivization.submodule_mk]
      exact Submodule.span_mono (by simp)
    · rw [Projectivization.submodule_mk, Submodule.span_le]
      simp only [Set.singleton_subset_iff]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    · rw [Projectivization.submodule_mk, Submodule.span_le]
      simp only [Set.singleton_subset_iff]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))

/-- The same coefficient, embedded into the real numbers used by `Basic`. -/
def projectiveCoefficientReal (p : Point F3 Vec) : ℝ :=
  (projectiveCoefficient p : ℝ)

/-- The counterexample as an intrinsic degree-one function on the Grassmannian
`J₃(4,2)`. -/
def intrinsicValue (W : Grassmannian F3 Vec 2) : ℝ :=
  ∑ p : Point F3 Vec,
    projectiveCoefficientReal p * pointIndicator F3 Vec p W

theorem intrinsicValue_hasDegreeOne : HasDegreeOne F3 Vec intrinsicValue := by
  exact ⟨projectiveCoefficientReal, fun _ ↦ rfl⟩

/-- The precise finite-geometry bridge still needed to transfer the executable
line-basis calculation to the intrinsic projective-space sum.

Mathematically, choose a basis `u,v` of `W`; its projective points are represented
by `u`, `v`, `u+v`, and `u-v`.  Proving this directly against the quotient-based
`Fintype.ofFinite` enumeration is the only content of this proposition.
-/
def IntrinsicValueBridge : Prop :=
  ∀ W : Grassmannian F3 Vec 2,
    ∃ u v : Vec, Independent u v ∧ intrinsicValue W = (value u v : ℝ)

/-- The smallest remaining value bridge: evaluate the incidence sum on the
explicit span of an independent pair. -/
def IntrinsicLineSumBridge : Prop :=
  ∀ (u v : Vec) (h : Independent u v),
    intrinsicValue (lineOfBasis u v h) = (value u v : ℝ)

theorem intrinsicValueBridge_of_lineSumBridge (hline : IntrinsicLineSumBridge) :
    IntrinsicValueBridge := by
  intro W
  rcases exists_independent_span_eq W with ⟨u, v, huv, hW⟩
  refine ⟨u, v, huv, ?_⟩
  have heq : lineOfBasis u v huv = W := by
    apply Subtype.ext
    exact hW.symm
  rw [← heq]
  exact hline u v huv

/-- Once the finite projective-line enumeration lemma is supplied, Booleanity of
the intrinsic function follows immediately from the verified exhaustive result. -/
theorem intrinsicValue_isBoolean_of_bridge (hbridge : IntrinsicValueBridge) :
    IsBoolean F3 Vec intrinsicValue := by
  intro W
  rcases hbridge W with ⟨u, v, huv, hW⟩
  rcases value_isBoolean u v huv with hval | hval
  · left
    rw [hW, hval]
    norm_num
  · right
    rw [hW, hval]
    norm_num

/-- The intrinsic dual coordinate: `1` precisely when the whole two-subspace is
orthogonal to the projective point `r`. -/
def intrinsicDualValue (r : Point F3 Vec) (W : Grassmannian F3 Vec 2) : ℝ := by
  classical
  exact if ∀ x : W.1, dot x.1 r.rep = 0 then 1 else 0

/-- The paper's eight trivial families, stated directly for functions on the
intrinsic Grassmannian. -/
def IntrinsicIsTrivial (f : Grassmannian F3 Vec 2 → ℝ) : Prop :=
  f = 0 ∨
  f = 1 ∨
  (∃ p : Point F3 Vec, f = pointIndicator F3 Vec p) ∨
  (∃ p : Point F3 Vec, f = fun W ↦ 1 - pointIndicator F3 Vec p W) ∨
  (∃ r : Point F3 Vec, f = intrinsicDualValue r) ∨
  (∃ r : Point F3 Vec, f = fun W ↦ 1 - intrinsicDualValue r W) ∨
  (∃ p r : Point F3 Vec, dot p.rep r.rep ≠ 0 ∧
    f = fun W ↦ pointIndicator F3 Vec p W + intrinsicDualValue r W) ∨
  (∃ p r : Point F3 Vec, dot p.rep r.rep ≠ 0 ∧
    f = fun W ↦ 1 - pointIndicator F3 Vec p W - intrinsicDualValue r W)

/-- The remaining nontriviality bridge is purely extensional: restricting an
intrinsic trivial function to line bases must produce one of the executable
trivial functions above. -/
def IntrinsicTrivialityBridge : Prop :=
  IntrinsicIsTrivial intrinsicValue → IsTrivial value

/-- Intrinsic nontriviality follows immediately from the verified finite
nontriviality check once coordinate compatibility is established. -/
theorem intrinsicValue_not_trivial_of_bridge (hbridge : IntrinsicTrivialityBridge) :
    ¬IntrinsicIsTrivial intrinsicValue := by
  intro h
  exact value_not_trivial (hbridge h)

end

end GrassmannDegreeOne.Counterexample
