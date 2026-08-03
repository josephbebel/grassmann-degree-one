import GrassmannDegreeOne.GeneralCoefficientIsolation
import GrassmannDegreeOne.CoefficientAffineRamseyConclusion
import GrassmannDegreeOne.ProjectiveLineChart

/-! # From a complete affine chart to coefficient isolation -/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization OnePoint

variable (K : Type*) [Field K] [Finite K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A nonzero direction in `S` is linearly independent from every vector
`z+p` with `z ∈ S` and `p ∉ S`. -/
theorem projectivePairMap_injective_submodule_outside
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (x z : S) (hx : x ≠ 0) :
    Function.Injective (projectivePairMap K (x : V) ((z : V) + p)) := by
  intro a b hab
  have hpQ : S.mkQ p ≠ 0 := by
    simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hp
  have hxQ : S.mkQ (x : V) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact x.property
  have hzQ : S.mkQ (z : V) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact z.property
  have habQ : a.2 • S.mkQ p = b.2 • S.mkQ p := by
    have h := congrArg S.mkQ hab
    simpa [projectivePairMap, map_add, map_smul, hxQ, hzQ] using h
  have hab2 : a.2 = b.2 := by
    exact smul_left_injective K hpQ habQ
  have hxV : (x : V) ≠ 0 := by exact Subtype.coe_ne_coe.mpr hx
  have hab1 : a.1 = b.1 := by
    have h : a.1 • (x : V) = b.1 • (x : V) := by
      simpa [projectivePairMap, hab2] using hab
    exact smul_left_injective K hxV h
  exact Prod.ext hab1 hab2

/-- On a projective line with a zero coefficient at infinity and one common
coefficient on all affine points, Booleanity forces that common value to be
`0` or `1/q`. -/
theorem constantAffineLine_value_zero_or_invCard
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (x y : V) (hxy : Function.Injective (projectivePairMap K x y))
    (d : ℝ)
    (hinfinity : c (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 = 0)
    (haffine : ∀ a : K,
      c (projectiveLineChart K x y hxy (a : OnePoint K)).1 = d) :
    d = 0 ∨ d = 1 / (Nat.card K : ℝ) := by
  let L := projectiveLineOfPair K x y hxy
  have hvalue : f L = (Nat.card K : ℝ) * d := by
    calc
      f L = ∑ p : Point K V, c p * pointIndicator K V p L := hc L
      _ = c (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 +
          ∑ a : K, c (projectiveLineChart K x y hxy (a : OnePoint K)).1 :=
        sum_pointIndicator_projectiveLineOfPair K x y hxy c
      _ = (Nat.card K : ℝ) * d := by
        rw [hinfinity]
        simp_rw [haffine]
        rw [zero_add, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_eq_nat_card]
  rcases hbool L with hzero | hone
  · left
    have hq : (Nat.card K : ℝ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    rw [hvalue] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hq
  · right
    have hq : (Nat.card K : ℝ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    rw [hvalue] at hone
    apply (eq_div_iff hq).2
    simpa [mul_comm] using hone

/-- The second explicit line has the target at affine coordinate zero, a
zero reference coefficient at infinity, and `q-1` remaining affine points
of value `d`. -/
theorem lineRemainder_eq_card_sub_one_mul_of_chart
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hc : IsCoefficientExpansion K V f c)
    (x y : V) (hxy : Function.Injective (projectivePairMap K x y))
    (d : ℝ)
    (hinfinity : c (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 = 0)
    (hnonzero : ∀ a : K, a ≠ 0 →
      c (projectiveLineChart K x y hxy (a : OnePoint K)).1 = d) :
    lineRemainder K V c
        (projectiveLineChart K x y hxy ((0 : K) : OnePoint K)).1
        (projectiveLineOfPair K x y hxy) =
      ((Nat.card K : ℝ) - 1) * d := by
  classical
  let L := projectiveLineOfPair K x y hxy
  let p := (projectiveLineChart K x y hxy ((0 : K) : OnePoint K)).1
  have hpL : memSubspace K V p L.1 :=
    (projectiveLineChart K x y hxy ((0 : K) : OnePoint K)).2
  have hexp := expansion_at_line_eq_coefficient_add_remainder
    K V hc p L hpL
  have hline : f L = c p + ((Nat.card K : ℝ) - 1) * d := by
    calc
      f L = ∑ r : Point K V, c r * pointIndicator K V r L := hc L
      _ = c (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 +
          ∑ a : K, c (projectiveLineChart K x y hxy (a : OnePoint K)).1 :=
        sum_pointIndicator_projectiveLineOfPair K x y hxy c
      _ = c p + ((Nat.card K : ℝ) - 1) * d := by
        rw [hinfinity, zero_add]
        rw [← Finset.sum_erase_add Finset.univ
          (fun a : K ↦ c (projectiveLineChart K x y hxy (a : OnePoint K)).1)
          (Finset.mem_univ 0)]
        have herase : ∑ a ∈ (Finset.univ.erase (0 : K)),
            c (projectiveLineChart K x y hxy (a : OnePoint K)).1 =
              ((Fintype.card K - 1 : ℕ) : ℝ) * d := by
          calc
            _ = ∑ _a ∈ (Finset.univ.erase (0 : K)), d := by
              apply Finset.sum_congr rfl
              intro a ha
              exact hnonzero a (Finset.ne_of_mem_erase ha)
            _ = ((Fintype.card K - 1 : ℕ) : ℝ) * d := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp
        rw [herase]
        have hcardpos : 0 < Fintype.card K := Fintype.card_pos
        have hcast : ((Fintype.card K - 1 : ℕ) : ℝ) =
            (Nat.card K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one,
            Fintype.card_eq_nat_card]
        rw [hcast]
        simp only [p]
        ring
  change lineRemainder K V c p L = ((Nat.card K : ℝ) - 1) * d
  linarith

/-- Strongest direct two-line handoff from a complete affine-chart
construction to `AffineFlatIsolationWitness`.

The chart/Ramsey layer must supply the two injective pair maps, the two zero
reference coefficients, and the stated coefficient homogeneity.  These are
exactly the geometric/reference-zero hypotheses not contained in
`exists_completeCoefficientAffineChart` itself. -/
noncomputable def affineFlatIsolationWitness_of_two_projectiveLines
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (x t y : V)
    (hxy : Function.Injective (projectivePairMap K x y))
    (hty : Function.Injective (projectivePairMap K t y))
    (d : ℝ)
    (hxzero : c (projectiveLineChart K x y hxy (∞ : OnePoint K)).1 = 0)
    (htzero : c (projectiveLineChart K t y hty (∞ : OnePoint K)).1 = 0)
    (hfirst : ∀ a : K,
      c (projectiveLineChart K x y hxy (a : OnePoint K)).1 = d)
    (hsecond : ∀ a : K, a ≠ 0 →
      c (projectiveLineChart K t y hty (a : OnePoint K)).1 = d) :
    AffineFlatIsolationWitness K V c
      (projectiveLineChart K t y hty ((0 : K) : OnePoint K)).1 where
  sliceValue := d
  sliceValue_mem := constantAffineLine_value_zero_or_invCard
    K hbool hc x y hxy d hxzero hfirst
  isolationLine := projectiveLineOfPair K t y hty
  point_mem := (projectiveLineChart K t y hty ((0 : K) : OnePoint K)).2
  remainder_eq := lineRemainder_eq_card_sub_one_mul_of_chart
    K hc t y hty d htzero hsecond

/-- Direct specialization to the nonzero-layer clause produced by
`exists_completeCoefficientAffineChart`.

The complete chart supplies `hnonzero`.  What it does not supply, and what
is therefore explicit here, is a nonzero direction `e`, injectivity of the
two concrete pair maps, and vanishing of the two reference coefficients
`[E₀ e]` and `[t]`. -/
noncomputable def affineFlatIsolationWitness_of_completeChart
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    {r : ℕ} (S : Submodule K V) (p : V) (hp : p ∉ S)
    (E₀ : (Fin r → K) →ₗ[K] S) (t u₀ : S)
    (e : Fin r → K)
    (hpairE : Function.Injective
      (projectivePairMap K (E₀ e : V) ((u₀ : V) + p)))
    (hpairT : Function.Injective
      (projectivePairMap K (t : V) ((u₀ : V) + p)))
    (hEzero : c (Projectivization.mk K (E₀ e : V) (by
      intro he
      have hzero : projectivePairMap K (E₀ e : V) ((u₀ : V) + p)
          (1, 0) = 0 := by simp [projectivePairMap, he]
      have := hpairE (hzero.trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.fst this))) = 0)
    (htzero : c (Projectivization.mk K (t : V) (by
      intro ht
      have hzero : projectivePairMap K (t : V) ((u₀ : V) + p)
          (1, 0) = 0 := by simp [projectivePairMap, ht]
      have := hpairT (hzero.trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.fst this))) = 0)
    (hnonzero : ∀ α : K, α ≠ 0 →
      ∀ (x y : Fin r → K) (β γ : K),
        c (coefficientChartPoint K S p hp
          (E₀ x + β • t + α • u₀)) =
        c (coefficientChartPoint K S p hp
          (E₀ y + γ • t + α • u₀))) :
    AffineFlatIsolationWitness K V c
      (coefficientChartPoint K S p hp u₀) := by
  let d := c (coefficientChartPoint K S p hp u₀)
  have hxzero : c (projectiveLineChart K (E₀ e : V) ((u₀ : V) + p)
      hpairE (∞ : OnePoint K)).1 = 0 := by
    simpa using hEzero
  have htzero' : c (projectiveLineChart K (t : V) ((u₀ : V) + p)
      hpairT (∞ : OnePoint K)).1 = 0 := by
    simpa using htzero
  have hfirst : ∀ a : K,
      c (projectiveLineChart K (E₀ e : V) ((u₀ : V) + p)
        hpairE (a : OnePoint K)).1 = d := by
    intro a
    have h := hnonzero 1 one_ne_zero (a • e) 0 0 0
    simpa [d, coefficientChartPoint, map_smul, projectiveLineChart_coe,
      add_assoc] using h
  have hsecond : ∀ a : K, a ≠ 0 →
      c (projectiveLineChart K (t : V) ((u₀ : V) + p)
        hpairT (a : OnePoint K)).1 = d := by
    intro a _ha
    have h := hnonzero 1 one_ne_zero 0 0 a 0
    simpa [d, coefficientChartPoint, projectiveLineChart_coe,
      add_assoc] using h
  simpa [coefficientChartPoint, projectiveLineChart_coe] using
    (affineFlatIsolationWitness_of_two_projectiveLines K hbool hc
      (E₀ e : V) (t : V) ((u₀ : V) + p) hpairE hpairT d
      hxzero htzero' hfirst hsecond)

/-- Complete-chart wrapper with the concrete pair independence and reference
zeros derived from their natural hypotheses. -/
noncomputable def affineFlatIsolationWitness_of_completeChart_zeroReference
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    {r : ℕ} (S : Submodule K V) (p : V) (hp : p ∉ S)
    (E₀ : (Fin r → K) →ₗ[K] S) (t u₀ : S)
    (hE₀ : Function.Injective E₀)
    (hu₀ : u₀ ∉ LinearMap.range E₀)
    (e : Fin r → K) (he : e ≠ 0) (ht : t ≠ 0)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0)
    (hnonzero : ∀ α : K, α ≠ 0 →
      ∀ (x y : Fin r → K) (β γ : K),
        c (coefficientChartPoint K S p hp
          (E₀ x + β • t + α • u₀)) =
        c (coefficientChartPoint K S p hp
          (E₀ y + γ • t + α • u₀))) :
    AffineFlatIsolationWitness K V c
      (coefficientChartPoint K S p hp u₀) := by
  have hEe : E₀ e ≠ 0 := fun h ↦ he (hE₀ (h.trans (map_zero E₀).symm))
  have hpairE := projectivePairMap_injective_submodule_outside
    K S p hp (E₀ e) u₀ hEe
  have hpairT := projectivePairMap_injective_submodule_outside
    K S p hp t u₀ ht
  have hEzero : c (Projectivization.mk K (E₀ e : V) (by
      exact Subtype.coe_ne_coe.mpr hEe)) = 0 := by
    apply hSzero
    change K ∙ (E₀ e : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact (E₀ e).property
  have htzero : c (Projectivization.mk K (t : V) (by
      exact Subtype.coe_ne_coe.mpr ht)) = 0 := by
    apply hSzero
    change K ∙ (t : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact t.property
  exact affineFlatIsolationWitness_of_completeChart K hbool hc S p hp
    E₀ t u₀ e hpairE hpairT hEzero htzero hnonzero

/-- The economical one-line form of the complete-chart handoff.

The line spanned by `E₀ e` and `u₀+p` does both jobs: all of its affine
points have the same coefficient `d`, its point at infinity lies in `S` and
has coefficient zero, and its affine point at coordinate zero is the target
`[u₀+p]`. -/
noncomputable def affineFlatIsolationWitness_of_completeChart_singleLine
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    {r : ℕ} (S : Submodule K V) (p : V) (hp : p ∉ S)
    (E₀ : (Fin r → K) →ₗ[K] S) (t u₀ : S)
    (hE₀ : Function.Injective E₀)
    (e : Fin r → K) (he : e ≠ 0)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0)
    (hnonzero : ∀ α : K, α ≠ 0 →
      ∀ (x y : Fin r → K) (β γ : K),
        c (coefficientChartPoint K S p hp
          (E₀ x + β • t + α • u₀)) =
        c (coefficientChartPoint K S p hp
          (E₀ y + γ • t + α • u₀))) :
    AffineFlatIsolationWitness K V c
      (coefficientChartPoint K S p hp u₀) := by
  let d := c (coefficientChartPoint K S p hp u₀)
  have hEe : E₀ e ≠ 0 := fun h ↦ he (hE₀ (h.trans (map_zero E₀).symm))
  have hpair := projectivePairMap_injective_submodule_outside
    K S p hp (E₀ e) u₀ hEe
  have hzero : c (projectiveLineChart K (E₀ e : V) ((u₀ : V) + p)
      hpair (∞ : OnePoint K)).1 = 0 := by
    apply hSzero
    rw [projectiveLineChart_infinity]
    change K ∙ (E₀ e : V) ≤ S
    rw [Submodule.span_singleton_le_iff_mem]
    exact (E₀ e).property
  have haffine : ∀ a : K,
      c (projectiveLineChart K (E₀ e : V) ((u₀ : V) + p)
        hpair (a : OnePoint K)).1 = d := by
    intro a
    have h := hnonzero 1 one_ne_zero (a • e) 0 0 0
    simpa [d, coefficientChartPoint, map_smul, projectiveLineChart_coe,
      add_assoc] using h
  simpa [coefficientChartPoint, projectiveLineChart_coe] using
    (affineFlatIsolationWitness_of_two_projectiveLines K hbool hc
      (E₀ e : V) (E₀ e : V) ((u₀ : V) + p) hpair hpair d
      hzero hzero haffine (fun a _ha ↦ haffine a))

/-- `r=1` specialization using the canonical direction `e(0)=1`. -/
noncomputable def affineFlatIsolationWitness_of_completeChart_finOne
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (E₀ : (Fin 1 → K) →ₗ[K] S) (t u₀ : S)
    (hE₀ : Function.Injective E₀)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0)
    (hnonzero : ∀ α : K, α ≠ 0 →
      ∀ (x y : Fin 1 → K) (β γ : K),
        c (coefficientChartPoint K S p hp
          (E₀ x + β • t + α • u₀)) =
        c (coefficientChartPoint K S p hp
          (E₀ y + γ • t + α • u₀))) :
    AffineFlatIsolationWitness K V c
      (coefficientChartPoint K S p hp u₀) := by
  let e : Fin 1 → K := fun _ ↦ 1
  have he : e ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  exact affineFlatIsolationWitness_of_completeChart_singleLine
    K hbool hc S p hp E₀ t u₀ hE₀ e he hSzero hnonzero

/-- The clauses returned by `exists_completeCoefficientAffineChart` at
`r=1`, packaged for the final isolation handoff. -/
structure CompleteCoefficientAffineChartOneData
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (c : Point K V → ℝ) where
  E₀ : (Fin 1 → K) →ₗ[K] S
  t : S
  u₀ : S
  injective : Function.Injective E₀
  transverse : u₀ ∉ LinearMap.range E₀
  zeroLayer : ∀ x y : Fin 1 → K,
    c (coefficientChartPoint K S p hp (t + E₀ x)) =
      c (coefficientChartPoint K S p hp (t + E₀ y))
  nonzeroLayers : ∀ α : K, α ≠ 0 →
    ∀ (x y : Fin 1 → K) (β γ : K),
      c (coefficientChartPoint K S p hp
        (E₀ x + β • t + α • u₀)) =
      c (coefficientChartPoint K S p hp
        (E₀ y + γ • t + α • u₀))

/-- Clean direct handoff from the complete `r=1` affine-chart output and
zero-on-reference-space hypothesis to the desired isolation witness. -/
noncomputable def CompleteCoefficientAffineChartOneData.isolationWitness
    [Fintype (Point K V)]
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f) (hc : IsCoefficientExpansion K V f c)
    (S : Submodule K V) (p : V) (hp : p ∉ S)
    (D : CompleteCoefficientAffineChartOneData K S p hp c)
    (hSzero : ∀ q : Point K V,
      memSubspace K V q S → c q = 0) :
    AffineFlatIsolationWitness K V c
      (coefficientChartPoint K S p hp D.u₀) :=
  affineFlatIsolationWitness_of_completeChart_finOne K hbool hc
    S p hp D.E₀ D.t D.u₀ D.injective hSzero D.nonzeroLayers

end GrassmannDegreeOne.GeneralQ
