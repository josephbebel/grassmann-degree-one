import GrassmannDegreeOne.GrassmannDuality
import GrassmannDegreeOne.Restriction
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Coordinates and sums on a projective line

An injective linear map `K × K → V` identifies its projective line with the
one-point extension `K ∪ {∞}`.  This module packages that identification and
the resulting decomposition of a line sum into its point at infinity and its
`q` affine points.
-/

namespace GrassmannDegreeOne

open scoped BigOperators LinearAlgebra.Projectivization OnePoint

variable (K : Type*) [Field K] [Finite K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The linear map `(a,b) ↦ a x + b y`. -/
def projectivePairMap (x y : V) : K × K →ₗ[K] V where
  toFun a := a.1 • x + a.2 • y
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' a b := by
    simp [smul_add, mul_smul]

/-- The projective line which is the range of an injective pair map. -/
def projectiveLineOfPair (x y : V)
    (hxy : Function.Injective (projectivePairMap K x y)) :
    Grassmannian K V 2 :=
  ⟨LinearMap.range (projectivePairMap K x y), by
    rw [LinearMap.finrank_range_of_inj hxy]
    simp⟩

/-- The standard `K ∪ {∞}` coordinates on the projective line spanned by
`x,y`.  Infinity represents `[x]`, while `a : K` represents `[a x + y]`. -/
noncomputable def projectiveLineChart (x y : V)
    (hxy : Function.Injective (projectivePairMap K x y)) :
    OnePoint K ≃
      Restriction.ContainedPoint (projectiveLineOfPair K x y hxy).1 := by
  classical
  let e : (K × K) ≃ₗ[K] LinearMap.range (projectivePairMap K x y) :=
    LinearEquiv.ofInjective (projectivePairMap K x y) hxy
  exact (OnePoint.equivProjectivization K).trans
    ((projectivizationLinearEquiv K ((LinearEquiv.finTwoArrow K K).trans e)).trans
      (Restriction.pointEquivContained
        (projectiveLineOfPair K x y hxy).1))

omit [Finite K] in
@[simp]
theorem projectiveLineChart_infinity (x y : V)
    (hxy : Function.Injective (projectivePairMap K x y)) :
    (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 =
      Projectivization.mk K x (by
        intro hx
        have hzero : projectivePairMap K x y (1, 0) = 0 := by
          simp [projectivePairMap, hx]
        have hp : ((1, 0) : K × K) = 0 := by
          apply hxy
          simpa [projectivePairMap] using hzero
        exact one_ne_zero (congrArg Prod.fst hp)) := by
  classical
  simp only [projectiveLineChart, Equiv.trans_apply,
    OnePoint.equivProjectivization_apply_infinity,
    projectivizationLinearEquiv, Restriction.pointEquivContained,
    Restriction.includePoint]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨1, ?_⟩
  change (1 : K) • x = projectivePairMap K x y (1, 0)
  simp [projectivePairMap]

omit [Finite K] in
@[simp]
theorem projectiveLineChart_coe (x y : V)
    (hxy : Function.Injective (projectivePairMap K x y)) (a : K) :
    (projectiveLineChart K x y hxy (a : OnePoint K)).1 =
      Projectivization.mk K (a • x + y) (by
        intro hzero
        have : projectivePairMap K x y (a, 1) = 0 := by
          simpa [projectivePairMap] using hzero
        have hp : ((a, 1) : K × K) = 0 := by
          apply hxy
          simpa [projectivePairMap] using this
        exact one_ne_zero (congrArg Prod.snd hp)) := by
  classical
  simp only [projectiveLineChart, Equiv.trans_apply,
    OnePoint.equivProjectivization_apply_coe,
    projectivizationLinearEquiv, Restriction.pointEquivContained,
    Restriction.includePoint]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨1, ?_⟩
  change (1 : K) • (a • x + y) = projectivePairMap K x y (a, 1)
  simp [projectivePairMap]

omit [Finite K] in
/-- Decompose an ambient incidence sum on the line into its point at infinity
and its `K`-indexed affine chart. -/
theorem sum_pointIndicator_projectiveLineOfPair
    [Fintype K] [Fintype (Point K V)] (x y : V)
    (hxy : Function.Injective (projectivePairMap K x y))
    (g : Point K V → ℝ) :
    (∑ p : Point K V,
        g p * pointIndicator K V p (projectiveLineOfPair K x y hxy)) =
      g (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 +
        ∑ a : K, g (projectiveLineChart K x y hxy (a : OnePoint K)).1 := by
  classical
  let L := projectiveLineOfPair K x y hxy
  let inside : Point K V → Prop := fun p => memSubspace K V p L.1
  let term : Point K V → ℝ := fun p =>
    if inside p then g p else 0
  have hambient :
      (∑ p : Point K V, g p * pointIndicator K V p L) =
        ∑ p : Point K V, term p := by
    apply Finset.sum_congr rfl
    intro p _
    simp [term, inside, pointIndicator]
  rw [hambient]
  have hfilter :
      (∑ p : Point K V, term p) =
        ∑ p ∈ Finset.univ.filter inside, term p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : inside p
    · simp [term, inside, hp]
    · simp [term, inside, hp]
  rw [hfilter]
  rw [Finset.sum_subtype (p := inside) (Finset.univ.filter inside)
    (by simp [inside]) term]
  have hcontained :
      (∑ p : Restriction.ContainedPoint L.1, term p.1) =
        ∑ p : Restriction.ContainedPoint L.1, g p.1 := by
    apply Finset.sum_congr rfl
    intro p _
    simp [term, inside, p.2]
  rw [hcontained]
  have hchart :=
    (projectiveLineChart K x y hxy).sum_comp (fun p => g p.1)
  rw [← hchart]
  exact Fintype.sum_option _

end GrassmannDegreeOne
