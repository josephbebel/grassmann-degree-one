import GrassmannDegreeOne.CounterexampleFinite
import GrassmannDegreeOne.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace GrassmannDegreeOne.Counterexample

/-! ## Bridge to the intrinsic Grassmannian model

The definitions below live on mathlib's actual projectivization and on the
`Grassmannian` from `Basic`.  We identify the four projective points on a line,
transport the executable calculation to the intrinsic incidence sum, and then
transport all eight trivial families in the opposite direction.
-/

open scoped LinearAlgebra.Projectivization

noncomputable section

local instance : Fintype (Point F3 Vec) := Fintype.ofFinite (Point F3 Vec)
local instance : DecidableEq (Point F3 Vec) := Classical.decEq _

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
    have hb : (b.repr xW 0) • b 0 + (b.repr xW 1) • b 1 = xW := by
      simpa only [Fin.sum_univ_two] using b.sum_repr xW
    exact congrArg Subtype.val hb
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

/-! A four-element parametrization of the projective points on a line. -/

private def lineCoords : Fin 4 → Fin 2 → F3
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![-1, 1]

private def lineVector (u v : Vec) (i : Fin 4) : Vec :=
  lineCoords i 0 • v + lineCoords i 1 • u

private theorem lineVector_zero (u v : Vec) : lineVector u v 0 = u := by
  simp [lineVector, lineCoords]

private theorem lineVector_one (u v : Vec) : lineVector u v 1 = v := by
  simp [lineVector, lineCoords]

private theorem lineVector_two (u v : Vec) : lineVector u v 2 = u + v := by
  simp [lineVector, lineCoords, add_comm]

private theorem lineVector_three (u v : Vec) : lineVector u v 3 = u - v := by
  simp [lineVector, lineCoords, sub_eq_add_neg, add_comm]

private theorem lineCoords_ne_zero : ∀ i : Fin 4, lineCoords i ≠ 0 := by
  decide +kernel

private theorem lineCoords_projectively_injective :
    ∀ (i j : Fin 4) (t : F3), t ≠ 0 → t • lineCoords j = lineCoords i → i = j := by
  decide +kernel

private theorem Independent.combo_injective {u v : Vec} (h : Independent u v) :
    Function.Injective (fun c : Fin 2 → F3 ↦ c 0 • v + c 1 • u) := by
  intro a b hab
  apply h.linearIndependent.fintypeLinearCombination_injective
  simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using hab

private theorem lineVector_ne (u v : Vec) (h : Independent u v) (i : Fin 4) :
    lineVector u v i ≠ 0 := by
  intro hi
  apply lineCoords_ne_zero i
  apply h.combo_injective
  simpa [lineVector] using hi

private def linePoint (u v : Vec) (h : Independent u v) (i : Fin 4) : Point F3 Vec :=
  Projectivization.mk F3 (lineVector u v i) (lineVector_ne u v h i)

private theorem linePoint_injective (u v : Vec) (h : Independent u v) :
    Function.Injective (linePoint u v h) := by
  intro i j hij
  rcases (Projectivization.mk_eq_mk_iff' F3 _ _
    (lineVector_ne u v h i) (lineVector_ne u v h j)).1 hij with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro ht0
    apply lineVector_ne u v h i
    simpa [ht0] using ht.symm
  apply lineCoords_projectively_injective i j t ht0
  apply h.combo_injective
  simpa [lineVector, smul_add, smul_smul] using ht

private theorem mem_line_iff_mem_image (u v : Vec) (h : Independent u v)
    (p : Point F3 Vec) :
    p.submodule ≤ (lineOfBasis u v h).1 ↔
      p ∈ Finset.univ.image (linePoint u v h) := by
  change p.submodule ≤ Submodule.span F3 ({u, v} : Set Vec) ↔
    p ∈ Finset.univ.image (linePoint u v h)
  rw [mem_span_pair_iff_four_points u v h]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [linePoint, lineVector_zero]⟩
    · exact ⟨1, by simp [linePoint, lineVector_one]⟩
    · exact ⟨2, by simp [linePoint, lineVector_two]⟩
    · exact ⟨3, by simp [linePoint, lineVector_three]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; simp [linePoint, lineVector_zero]
    · right; left; simp [linePoint, lineVector_one]
    · right; right; left; simp [linePoint, lineVector_two]
    · right; right; right; simp [linePoint, lineVector_three]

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

/-- The intrinsic projective-point sum on a line is the executable four-point
sum. -/
theorem IntrinsicLineSumBridge :
  ∀ (u v : Vec) (h : Independent u v),
    intrinsicValue (lineOfBasis u v h) = (value u v : ℝ) := by
  intro u v h
  classical
  let S : Finset (Point F3 Vec) := Finset.univ.image (linePoint u v h)
  have hmem (p : Point F3 Vec) :
      p.submodule ≤ (lineOfBasis u v h).1 ↔ p ∈ S :=
    mem_line_iff_mem_image u v h p
  have hsum : intrinsicValue (lineOfBasis u v h) = ∑ p ∈ S, projectiveCoefficientReal p := by
    have hfilter : Finset.univ.filter (fun p : Point F3 Vec ↦ p ∈ S) = S := by
      ext p
      simp
    rw [intrinsicValue, ← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ S <;> simp [pointIndicator, memSubspace, hmem, hp]
  rw [hsum]
  rw [Finset.sum_image (linePoint_injective u v h).injOn]
  simp only [Fin.sum_univ_four]
  simp [linePoint, lineVector_zero, lineVector_one, lineVector_two, lineVector_three,
    projectiveCoefficientReal, value]

/-- Every intrinsic two-subspace is represented by an executable line basis, and
the two evaluations agree. -/
theorem IntrinsicValueBridge :
    ∀ W : Grassmannian F3 Vec 2,
      ∃ u v : Vec, Independent u v ∧ intrinsicValue W = (value u v : ℝ) := by
  intro W
  rcases exists_independent_span_eq W with ⟨u, v, huv, hW⟩
  refine ⟨u, v, huv, ?_⟩
  have heq : lineOfBasis u v huv = W := by
    apply Subtype.ext
    exact hW.symm
  rw [← heq]
  exact IntrinsicLineSumBridge u v huv

/-- The intrinsic counterexample is Boolean. -/
theorem intrinsicValue_isBoolean :
    IsBoolean F3 Vec intrinsicValue := by
  intro W
  rcases IntrinsicValueBridge W with ⟨u, v, huv, hW⟩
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

theorem pointIndicator_lineOfBasis (p : Point F3 Vec) (u v : Vec)
    (h : Independent u v) :
    pointIndicator F3 Vec p (lineOfBasis u v h) =
      (pointValue p.rep u v : ℝ) := by
  classical
  have hiff : p.submodule ≤ Submodule.span F3 ({u, v} : Set Vec) ↔
      MemSpan p.rep u v := by
    constructor
    · intro hp
      have hrep : p.rep ∈ Submodule.span F3 ({u, v} : Set Vec) := by
        apply hp
        rw [Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self p.rep
      rcases Submodule.mem_span_pair.mp hrep with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    · rintro ⟨a, b, hab⟩
      rw [Projectivization.submodule_eq, Submodule.span_le]
      simp only [Set.singleton_subset_iff]
      apply Submodule.mem_span_pair.mpr
      exact ⟨a, b, hab.symm⟩
  by_cases hm : MemSpan p.rep u v
  · simp [pointIndicator, memSubspace, pointValue, lineOfBasis, hm, hiff.mpr hm]
  · have hn : ¬p.submodule ≤ Submodule.span F3 ({u, v} : Set Vec) :=
      fun hp ↦ hm (hiff.mp hp)
    simp [pointIndicator, memSubspace, pointValue, lineOfBasis, hm, hn]

theorem intrinsicDualValue_lineOfBasis (r : Point F3 Vec) (u v : Vec)
    (h : Independent u v) :
    intrinsicDualValue r (lineOfBasis u v h) =
      (dualValue r.rep u v : ℝ) := by
  classical
  have hiff :
      (∀ x : Vec, x ∈ (lineOfBasis u v h).1 → dot x r.rep = 0) ↔
        dot u r.rep = 0 ∧ dot v r.rep = 0 := by
    constructor
    · intro hall
      constructor
      · exact hall u (Submodule.subset_span (by simp))
      · exact hall v (Submodule.subset_span (by simp))
    · rintro ⟨hu, hv⟩ x hx
      rcases Submodule.mem_span_pair.mp hx with ⟨a, b, hab⟩
      change dot x r.rep = 0
      rw [← hab]
      have hdot : dot (a • u + b • v) r.rep =
          a * dot u r.rep + b * dot v r.rep := by
        simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdot, hu, hv]
      simp
  unfold intrinsicDualValue dualValue
  by_cases ho : dot u r.rep = 0 ∧ dot v r.rep = 0
  · simp [hiff, ho]
  · simp [hiff, ho]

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

/-- Restricting an intrinsic trivial function to line bases produces the
corresponding executable trivial function. -/
theorem IntrinsicTrivialityBridge :
    IntrinsicIsTrivial intrinsicValue → IsTrivial value := by
  intro h
  rcases h with hzero | hone | hpoint | hpointc | hdual | hdualc | hsum | hsumc
  · left
    intro u v huv
    have hreal : (value u v : ℝ) = 0 := calc
      _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
      _ = 0 := by simpa using congrFun hzero (lineOfBasis u v huv)
    exact_mod_cast hreal
  · right; left
    intro u v huv
    have hreal : (value u v : ℝ) = 1 := calc
      _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
      _ = 1 := by simpa using congrFun hone (lineOfBasis u v huv)
    exact_mod_cast hreal
  · right; right; left
    rcases hpoint with ⟨p, hp⟩
    exact ⟨p.rep, p.rep_nonzero, by
      intro u v huv
      have hreal : (value u v : ℝ) = (pointValue p.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = pointIndicator F3 Vec p (lineOfBasis u v huv) :=
          congrFun hp (lineOfBasis u v huv)
        _ = _ := pointIndicator_lineOfBasis p u v huv
      exact_mod_cast hreal⟩
  · right; right; right; left
    rcases hpointc with ⟨p, hp⟩
    exact ⟨p.rep, p.rep_nonzero, by
      intro u v huv
      have hreal : (value u v : ℝ) = 1 - (pointValue p.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = 1 - pointIndicator F3 Vec p (lineOfBasis u v huv) :=
          congrFun hp (lineOfBasis u v huv)
        _ = _ := by rw [pointIndicator_lineOfBasis]
      exact_mod_cast hreal⟩
  · right; right; right; right; left
    rcases hdual with ⟨r, hr⟩
    exact ⟨r.rep, r.rep_nonzero, by
      intro u v huv
      have hreal : (value u v : ℝ) = (dualValue r.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = intrinsicDualValue r (lineOfBasis u v huv) :=
          congrFun hr (lineOfBasis u v huv)
        _ = _ := intrinsicDualValue_lineOfBasis r u v huv
      exact_mod_cast hreal⟩
  · right; right; right; right; right; left
    rcases hdualc with ⟨r, hr⟩
    exact ⟨r.rep, r.rep_nonzero, by
      intro u v huv
      have hreal : (value u v : ℝ) = 1 - (dualValue r.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = 1 - intrinsicDualValue r (lineOfBasis u v huv) :=
          congrFun hr (lineOfBasis u v huv)
        _ = _ := by rw [intrinsicDualValue_lineOfBasis]
      exact_mod_cast hreal⟩
  · right; right; right; right; right; right; left
    rcases hsum with ⟨p, r, hpr, hsum⟩
    exact ⟨p.rep, r.rep, p.rep_nonzero, r.rep_nonzero, hpr, by
      intro u v huv
      have hreal : (value u v : ℝ) =
          (pointValue p.rep u v : ℝ) + (dualValue r.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = pointIndicator F3 Vec p (lineOfBasis u v huv) +
            intrinsicDualValue r (lineOfBasis u v huv) :=
          congrFun hsum (lineOfBasis u v huv)
        _ = _ := by rw [pointIndicator_lineOfBasis, intrinsicDualValue_lineOfBasis]
      exact_mod_cast hreal⟩
  · right; right; right; right; right; right; right
    rcases hsumc with ⟨p, r, hpr, hsum⟩
    exact ⟨p.rep, r.rep, p.rep_nonzero, r.rep_nonzero, hpr, by
      intro u v huv
      have hreal : (value u v : ℝ) =
          1 - (pointValue p.rep u v : ℝ) - (dualValue r.rep u v : ℝ) := calc
        _ = intrinsicValue (lineOfBasis u v huv) := (IntrinsicLineSumBridge u v huv).symm
        _ = 1 - pointIndicator F3 Vec p (lineOfBasis u v huv) -
            intrinsicDualValue r (lineOfBasis u v huv) :=
          congrFun hsum (lineOfBasis u v huv)
        _ = _ := by rw [pointIndicator_lineOfBasis, intrinsicDualValue_lineOfBasis]
      exact_mod_cast hreal⟩

/-- The intrinsic counterexample is not one of the eight trivial functions. -/
theorem intrinsicValue_not_trivial : ¬IntrinsicIsTrivial intrinsicValue := by
  intro h
  exact value_not_trivial (IntrinsicTrivialityBridge h)

end

end GrassmannDegreeOne.Counterexample
