import GrassmannDegreeOne.GeneralPlaneQuantization
import GrassmannDegreeOne.GrassmannConnectivity

set_option linter.style.haveILetI false

/-!
# The finite projective-plane design laws

This file supplies the geometric input isolated by
`GeneralQ.ProjectivePlaneDesignLaws`.  In a three-dimensional vector space:

* lines through a point correspond to projective points of the
  two-dimensional quotient by that point;
* two distinct points span a unique line; and
* two distinct lines intersect in a unique point.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (U : Type*) [AddCommGroup U] [Module K U]

namespace ProjectivePlaneGeometry

private theorem sum_prop_indicator_eq_card_subtype
    {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ a : A, if P a then (1 : ℝ) else 0) = Fintype.card {a // P a} := by
  classical
  norm_cast
  simp [Fintype.card_subtype]

omit [Finite K] in
/-- Distinct projective points represent disjoint one-dimensional
submodules. -/
theorem pointSubmodule_disjoint (p q : Point K U) (hpq : p ≠ q) :
    Disjoint p.submodule q.submodule := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  let r : Point K U := Projectivization.mk K x hx0
  have hrp : r.submodule ≤ p.submodule := by
    rw [Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact hx.1
  have hrq : r.submodule ≤ q.submodule := by
    rw [Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact hx.2
  have hrpEq : r.submodule = p.submodule :=
    Submodule.eq_of_le_of_finrank_eq hrp
      (r.finrank_submodule.trans p.finrank_submodule.symm)
  have hrqEq : r.submodule = q.submodule :=
    Submodule.eq_of_le_of_finrank_eq hrq
      (r.finrank_submodule.trans q.finrank_submodule.symm)
  apply hpq
  exact Projectivization.submodule_injective (hrpEq.symm.trans hrqEq)

omit [Finite K] in
/-- The span of two distinct projective points has vector-space dimension
two. -/
theorem pairSpan_finrank (p q : Point K U) (hpq : p ≠ q) :
    Module.finrank K (p.submodule ⊔ q.submodule : Submodule K U) = 2 := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    p.submodule q.submodule
  rw [(pointSubmodule_disjoint K U p q hpq).eq_bot,
    finrank_bot, add_zero, p.finrank_submodule, q.finrank_submodule] at hdim
  exact hdim

/-- The projective line spanned by two distinct points. -/
noncomputable def pairLine (p q : Point K U) (hpq : p ≠ q) :
    Grassmannian K U 2 :=
  ⟨p.submodule ⊔ q.submodule, pairSpan_finrank K U p q hpq⟩

omit [Finite K] in
theorem left_mem_pairLine (p q : Point K U) (hpq : p ≠ q) :
    memSubspace K U p (pairLine K U p q hpq).1 :=
  le_sup_left

omit [Finite K] in
theorem right_mem_pairLine (p q : Point K U) (hpq : p ≠ q) :
    memSubspace K U q (pairLine K U p q hpq).1 :=
  le_sup_right

omit [Finite K] in
/-- A line containing two distinct points is their span. -/
theorem pairLine_unique (p q : Point K U) (hpq : p ≠ q)
    (L : Grassmannian K U 2)
    (hpL : memSubspace K U p L.1) (hqL : memSubspace K U q L.1) :
    L = pairLine K U p q hpq := by
  letI : FiniteDimensional K L.1 :=
    FiniteDimensional.of_finrank_pos (by rw [L.2]; omega)
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le hpL hqL
  · change Module.finrank K (p.submodule ⊔ q.submodule : Submodule K U) =
      Module.finrank K L.1
    rw [pairSpan_finrank K U p q hpq, L.2]

omit [Finite K] in
/-- Two distinct points lie on exactly one projective line, in the numerical
form used by the inverse-incidence calculation. -/
theorem lineThroughPair
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (p q : Point K U) (hpq : p ≠ q) :
    (∑ L : Grassmannian K U 2,
      planeIncidenceValue K U p L * planeIncidenceValue K U q L) = 1 := by
  classical
  rw [Finset.sum_eq_single_of_mem (pairLine K U p q hpq)
    (Finset.mem_univ _) ]
  · simp [planeIncidenceValue, left_mem_pairLine, right_mem_pairLine]
  · intro L _ hL
    by_cases hpL : memSubspace K U p L.1
    · by_cases hqL : memSubspace K U q L.1
      · exact False.elim (hL (pairLine_unique K U p q hpq L hpL hqL))
      · simp [planeIncidenceValue, hqL]
    · simp [planeIncidenceValue, hpL]

omit [Finite K] in
/-- Distinct projective lines in a three-dimensional vector space have a
one-dimensional intersection. -/
theorem lineInf_finrank (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M) :
    Module.finrank K (L.1 ⊓ M.1 : Submodule K U) = 1 := by
  letI : FiniteDimensional K U :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hformula := Submodule.finrank_sup_add_finrank_inf_eq L.1 M.1
  have hsup : Module.finrank K (L.1 ⊔ M.1 : Submodule K U) ≤ 3 := by
    exact (Submodule.finrank_le (L.1 ⊔ M.1)).trans_eq hdim
  have hinfLe : Module.finrank K (L.1 ⊓ M.1 : Submodule K U) ≤ 2 := by
    exact (Submodule.finrank_mono inf_le_left).trans_eq L.2
  have hinfNe : Module.finrank K (L.1 ⊓ M.1 : Submodule K U) ≠ 2 := by
    intro hinf
    have hIL : L.1 ⊓ M.1 = L.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hinf.trans L.2.symm)
    have hIM : L.1 ⊓ M.1 = M.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hinf.trans M.2.symm)
    exact hLM (Subtype.ext (hIL.symm.trans hIM))
  rw [L.2, M.2] at hformula
  omega

/-- The unique projective point represented by the intersection of two
distinct projective lines. -/
noncomputable def lineIntersectionPoint
    (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M) : Point K U :=
  Projectivization.mk'' (L.1 ⊓ M.1) (lineInf_finrank K U hdim L M hLM)

omit [Finite K] in
theorem lineIntersectionPoint_mem_left
    (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M) :
    memSubspace K U (lineIntersectionPoint K U hdim L M hLM) L.1 := by
  unfold memSubspace lineIntersectionPoint
  rw [Projectivization.submodule_mk'']
  exact inf_le_left

omit [Finite K] in
theorem lineIntersectionPoint_mem_right
    (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M) :
    memSubspace K U (lineIntersectionPoint K U hdim L M hLM) M.1 := by
  unfold memSubspace lineIntersectionPoint
  rw [Projectivization.submodule_mk'']
  exact inf_le_right

omit [Finite K] in
/-- A projective point on both of two distinct lines is their intersection
point. -/
theorem lineIntersectionPoint_unique
    (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M)
    (p : Point K U) (hpL : memSubspace K U p L.1)
    (hpM : memSubspace K U p M.1) :
    p = lineIntersectionPoint K U hdim L M hLM := by
  apply Projectivization.submodule_injective
  have hsub : (lineIntersectionPoint K U hdim L M hLM).submodule =
      L.1 ⊓ M.1 := by
    unfold lineIntersectionPoint
    rw [Projectivization.submodule_mk'']
  rw [hsub]
  letI : FiniteDimensional K (L.1 ⊓ M.1 : Submodule K U) :=
    FiniteDimensional.of_finrank_pos (by
      rw [lineInf_finrank K U hdim L M hLM]
      omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · exact le_inf hpL hpM
  · rw [p.finrank_submodule, lineInf_finrank K U hdim L M hLM]

omit [Finite K] in
/-- Two distinct projective lines meet in exactly one projective point, in
the numerical form used by the inverse-incidence calculation. -/
theorem pointOnPair
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hdim : Module.finrank K U = 3)
    (L M : Grassmannian K U 2) (hLM : L ≠ M) :
    (∑ p : Point K U,
      planeIncidenceValue K U p L * planeIncidenceValue K U p M) = 1 := by
  classical
  let p₀ := lineIntersectionPoint K U hdim L M hLM
  rw [Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ _)]
  · simp [planeIncidenceValue, p₀,
      lineIntersectionPoint_mem_left, lineIntersectionPoint_mem_right]
  · intro p _ hp
    by_cases hpL : memSubspace K U p L.1
    · by_cases hpM : memSubspace K U p M.1
      · exact False.elim
          (hp (lineIntersectionPoint_unique K U hdim L M hLM p hpL hpM))
      · simp [planeIncidenceValue, hpM]
    · simp [planeIncidenceValue, hpL]

/-- There are exactly `q+1` projective lines through a given projective
point.  The quotient correspondence identifies them with the projective
points of the two-dimensional quotient by that point. -/
theorem linesThroughPoint
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hdim : Module.finrank K U = 3) (p : Point K U) :
    (∑ L : Grassmannian K U 2, planeIncidenceValue K U p L) =
      (Nat.card K : ℝ) + 1 := by
  classical
  letI : FiniteDimensional K U :=
    FiniteDimensional.of_finrank_pos (by omega)
  letI : Fintype K := Fintype.ofFinite K
  have hquot : Module.finrank K (U ⧸ p.submodule) = 2 := by
    have hq := p.submodule.finrank_quotient_add_finrank
    rw [p.finrank_submodule, hdim] at hq
    omega
  let bQ := Module.finBasisOfFinrankEq K (U ⧸ p.submodule) hquot
  letI : Finite (U ⧸ p.submodule) :=
    Finite.of_injective (fun x ↦ bQ.repr x) bQ.repr.injective
  letI : Fintype (Point K (U ⧸ p.submodule)) := Fintype.ofFinite _
  letI : Fintype (Grassmannian K (U ⧸ p.submodule) 1) :=
    Fintype.ofEquiv (Point K (U ⧸ p.submodule))
      (Projectivization.equivSubmodule K (U ⧸ p.submodule))
  simp only [planeIncidenceValue]
  rw [sum_prop_indicator_eq_card_subtype]
  change (Fintype.card (GrassmannGraph.fixedPointSet K U (k := 2) p) : ℝ) = _
  norm_cast
  calc
    Fintype.card (GrassmannGraph.fixedPointSet K U (k := 2) p) =
        Fintype.card (Grassmannian K (U ⧸ p.submodule) 1) := by
      exact Fintype.card_congr
        (GrassmannGraph.quotientFixedPointEquiv K U (k := 2) (by decide) p).symm
    _ = Fintype.card (Point K (U ⧸ p.submodule)) := by
      exact Fintype.card_congr
        (Projectivization.equivSubmodule K (U ⧸ p.submodule)).symm
    _ = Nat.card K + 1 := by
      rw [← Nat.card_eq_fintype_card,
        Projectivization.card_of_finrank_two K (U ⧸ p.submodule) hquot]

/-- The standard finite projective-plane geometry constructs all the design
laws required by `GeneralPlaneQuantization`. -/
theorem projectivePlaneDesignLaws
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hdim : Module.finrank K U = 3) :
    ProjectivePlaneDesignLaws K U where
  dimension := hdim
  linesThroughPoint := linesThroughPoint K U hdim
  lineThroughPair := lineThroughPair K U
  pointOnPair := pointOnPair K U hdim

/-- Consequently, point incidence functions form a basis for real-valued
functions on the projective lines of every finite projective plane. -/
theorem planeIncidenceBasis
    [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]
    (hdim : Module.finrank K U = 3) : PlaneIncidenceBasis K U :=
  (projectivePlaneDesignLaws K U hdim).planeIncidenceBasis

end ProjectivePlaneGeometry

end GrassmannDegreeOne.GeneralQ
