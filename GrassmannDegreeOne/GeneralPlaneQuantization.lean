import GrassmannDegreeOne.ProjectiveRamsey
import GrassmannDegreeOne.Restriction
import Mathlib.Basic.Finite.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane coefficient quantization over a finite field

This file isolates the first general-field input in the proof of the main
classification theorem.  On a three-dimensional space, the point-line
incidence functions must form a basis.  We package that genuine incidence
fact as `PlaneIncidenceBasis` and prove its formal consequences:

* every Boolean plane function has canonical point coefficients;
* uniqueness puts every coefficient in one finite palette; and
* any ambient coefficient function known to use this palette gives a finite
  projective-point coloring to which `ProjectiveRamsey.Statement` applies.

The construction of `PlaneIncidenceBasis` itself is deliberately separate.
It is the finite-projective incidence calculation, whereas the quantization
and Ramsey interface below are field-independent packaging.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (U : Type*) [AddCommGroup U] [Module K U]

/-- A specified point-coefficient expansion. -/
def IsCoefficientExpansion [Fintype (Point K U)] {k : ℕ}
    (g : Grassmannian K U k → ℝ) (c : Point K U → ℝ) : Prop :=
  ∀ L, g L = ∑ p, c p * pointIndicator K U p L

omit [Finite K] in
/-- Restriction preserves a specified coefficient vector, not merely the
existence of some degree-one expansion.  This witness-preserving form is what
allows plane uniqueness to quantize the original ambient coefficients. -/
theorem IsCoefficientExpansion.restrict
    {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype (Point K V)] (S : Submodule K V)
    [Fintype (Point K S)] {k : ℕ}
    {f : Grassmannian K V k → ℝ} {c : Point K V → ℝ}
    (hc : IsCoefficientExpansion K V f c) :
    IsCoefficientExpansion K S (Restriction.restrict S f)
      (fun p => c (Restriction.includePoint S p)) := by
  classical
  intro W
  rw [Restriction.restrict, hc]
  let term : Point K V → ℝ := fun p =>
    c p * pointIndicator K V p (Restriction.includeGrassmannian S W)
  change (∑ p, term p) = _
  calc
    ∑ p, term p =
        ∑ p ∈ Finset.univ.filter (fun p => memSubspace K V p S), term p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [term, Restriction.pointIndicator_eq_zero_of_not_mem S p hp]
    _ = ∑ p : Point K S, term (Restriction.includePoint S p) := by
      symm
      refine Finset.sum_bij (fun p _ => Restriction.includePoint S p) ?_ ?_ ?_ ?_
      · intro p _
        simp [Restriction.includePoint_mem]
      · intro p₁ _ p₂ _ h
        exact (Projectivization.map_injective S.subtype S.injective_subtype) h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let q := (Restriction.pointEquivContained S).symm ⟨p, hp⟩
        refine ⟨q, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val
          ((Restriction.pointEquivContained S).apply_symm_apply ⟨p, hp⟩)
      · intro p _
        rfl
    _ = ∑ p : Point K S,
        c (Restriction.includePoint S p) * pointIndicator K S p W := by
      apply Finset.sum_congr rfl
      intro p _
      simp [term, Restriction.pointIndicator_includePoint]

/-- The incidence-basis fact on a projective plane.  Existence says that the
point indicators span all real functions on its lines; uniqueness says that
the resulting coefficient vector is determined by the function. -/
structure PlaneIncidenceBasis [Fintype (Point K U)]
    [Fintype (Grassmannian K U 2)] : Prop where
  dimension : Module.finrank K U = 3
  existsExpansion : ∀ g : Grassmannian K U 2 → ℝ,
    ∃ c : Point K U → ℝ, IsCoefficientExpansion K U g c
  coefficientUnique : ∀ (g : Grassmannian K U 2 → ℝ)
    (c d : Point K U → ℝ),
    IsCoefficientExpansion K U g c →
      IsCoefficientExpansion K U g d → c = d

/-- The `0`/`1` incidence value between a projective point and a projective
line in a three-dimensional vector space. -/
noncomputable def planeIncidenceValue (p : Point K U)
    (L : Grassmannian K U 2) : ℝ :=
  if memSubspace K U p L.1 then 1 else 0

/-- The four projective-plane design counts needed to invert the incidence
matrix.  They are stated as real sums so the subsequent inversion proof is
pure algebra; a geometric module can discharge them from cardinality lemmas.

The first two incidence fields say that every point is on `q+1` lines and
two distinct points determine one line.  The final field says that two
distinct lines meet in one point.  The remaining design count, that every
line contains `q+1` points, is proved below directly from projectivization
cardinality. -/
structure ProjectivePlaneDesignLaws [Fintype (Point K U)]
    [Fintype (Grassmannian K U 2)] : Prop where
  dimension : Module.finrank K U = 3
  linesThroughPoint : ∀ p : Point K U,
    (∑ L : Grassmannian K U 2, planeIncidenceValue K U p L) =
      (Nat.card K : ℝ) + 1
  lineThroughPair : ∀ p q : Point K U, p ≠ q →
    (∑ L : Grassmannian K U 2,
      planeIncidenceValue K U p L * planeIncidenceValue K U q L) = 1
  pointOnPair : ∀ L M : Grassmannian K U 2, L ≠ M →
    (∑ p : Point K U,
      planeIncidenceValue K U p L * planeIncidenceValue K U p M) = 1

/-- The inverse-incidence weight: `1/(q+1)` on an incident pair and
`-1/(q(q+1))` off it, written affinely in the `0`/`1` incidence value. -/
noncomputable def planeInverseWeight (p : Point K U)
    (L : Grassmannian K U 2) : ℝ :=
  let q : ℝ := Nat.card K
  let a := 1 / (q + 1)
  let b := -(1 / (q * (q + 1)))
  b + (a - b) * planeIncidenceValue K U p L

namespace ProjectivePlaneDesignLaws

variable [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]

noncomputable local instance : DecidableEq (Point K U) := Classical.decEq _
noncomputable local instance : DecidableEq (Grassmannian K U 2) := Classical.decEq _

private theorem sum_prop_indicator_eq_card_subtype
    {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ a : A, if P a then (1 : ℝ) else 0) = Fintype.card {a // P a} := by
  classical
  norm_cast
  simp [Fintype.card_subtype]

/-- A projective line contains exactly `q+1` projective points.  This is the
one design law that follows immediately by identifying its contained ambient
points with the projectivization of its underlying two-dimensional space. -/
theorem pointsOnLine (_D : ProjectivePlaneDesignLaws K U)
    (L : Grassmannian K U 2) :
    (∑ p : Point K U, planeIncidenceValue K U p L) =
      (Nat.card K : ℝ) + 1 := by
  classical
  simp only [planeIncidenceValue]
  rw [sum_prop_indicator_eq_card_subtype]
  change (Fintype.card (Restriction.ContainedPoint L.1) : ℝ) = _
  norm_cast
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Restriction.pointEquivContained L.1).symm,
    Projectivization.card_of_finrank_two K L.1 L.2]

/-- The design counts give a left inverse indexed by projective points. -/
theorem point_inverse_matrix (D : ProjectivePlaneDesignLaws K U)
    (p q : Point K U) :
    (∑ L : Grassmannian K U 2,
      planeInverseWeight K U p L * planeIncidenceValue K U q L) =
        if p = q then 1 else 0 := by
  classical
  have hq : (Nat.card K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hq1 : (Nat.card K : ℝ) + 1 ≠ 0 := by positivity
  calc
    (∑ L : Grassmannian K U 2,
        planeInverseWeight K U p L * planeIncidenceValue K U q L) =
        -(1 / ((Nat.card K : ℝ) * ((Nat.card K : ℝ) + 1))) *
            (∑ L, planeIncidenceValue K U q L) +
          (1 / ((Nat.card K : ℝ) + 1) -
              -(1 / ((Nat.card K : ℝ) * ((Nat.card K : ℝ) + 1)))) *
            (∑ L, planeIncidenceValue K U p L *
              planeIncidenceValue K U q L) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro L _
      simp only [planeInverseWeight]
      ring
    _ = if p = q then 1 else 0 := by
      by_cases hpq : p = q
      · subst q
        rw [ite_eq_left rfl, D.linesThroughPoint]
        have hsq : (∑ L : Grassmannian K U 2,
            planeIncidenceValue K U p L * planeIncidenceValue K U p L) =
              (∑ L : Grassmannian K U 2,
                planeIncidenceValue K U p L) := by
          apply Finset.sum_congr rfl
          intro L _
          unfold planeIncidenceValue
          split <;> norm_num
        rw [hsq, D.linesThroughPoint]
        field_simp [hq, hq1]
        ; ring
      · rw [ite_eq_right hpq, D.linesThroughPoint, D.lineThroughPair p q hpq]
        field_simp [hq, hq1]
        ; ring

/-- Dually, the same weights give a right inverse indexed by lines. -/
theorem line_inverse_matrix (D : ProjectivePlaneDesignLaws K U)
    (L M : Grassmannian K U 2) :
    (∑ p : Point K U,
      planeIncidenceValue K U p L * planeInverseWeight K U p M) =
        if L = M then 1 else 0 := by
  classical
  have hq : (Nat.card K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hq1 : (Nat.card K : ℝ) + 1 ≠ 0 := by positivity
  calc
    (∑ p : Point K U,
        planeIncidenceValue K U p L * planeInverseWeight K U p M) =
        -(1 / ((Nat.card K : ℝ) * ((Nat.card K : ℝ) + 1))) *
            (∑ p, planeIncidenceValue K U p L) +
          (1 / ((Nat.card K : ℝ) + 1) -
              -(1 / ((Nat.card K : ℝ) * ((Nat.card K : ℝ) + 1)))) *
            (∑ p, planeIncidenceValue K U p L *
              planeIncidenceValue K U p M) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [planeInverseWeight]
      ring
    _ = if L = M then 1 else 0 := by
      by_cases hLM : L = M
      · subst M
        rw [ite_eq_left rfl, D.pointsOnLine]
        have hsq : (∑ p : Point K U,
            planeIncidenceValue K U p L * planeIncidenceValue K U p L) =
              (∑ p : Point K U, planeIncidenceValue K U p L) := by
          apply Finset.sum_congr rfl
          intro p _
          unfold planeIncidenceValue
          split <;> norm_num
        rw [hsq, D.pointsOnLine]
        field_simp [hq, hq1]
        ; ring
      · rw [ite_eq_right hLM, D.pointsOnLine, D.pointOnPair L M hLM]
        field_simp [hq, hq1]
        ; ring

/-- Explicit coefficients obtained by applying the inverse incidence
matrix to a function on projective lines. -/
noncomputable def inverseCoefficient (_D : ProjectivePlaneDesignLaws K U)
    (g : Grassmannian K U 2 → ℝ) (p : Point K U) : ℝ :=
  ∑ L, planeInverseWeight K U p L * g L

theorem inverseCoefficient_expansion (D : ProjectivePlaneDesignLaws K U)
    (g : Grassmannian K U 2 → ℝ) :
    IsCoefficientExpansion K U g (inverseCoefficient K U D g) := by
  classical
  intro L
  change g L = ∑ p, (∑ M, planeInverseWeight K U p M * g M) *
    planeIncidenceValue K U p L
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ M : Grassmannian K U 2,
        ∑ p : Point K U,
          (planeInverseWeight K U p M * g M) *
            planeIncidenceValue K U p L) =
        ∑ M : Grassmannian K U 2,
          (∑ p : Point K U,
            planeIncidenceValue K U p L * planeInverseWeight K U p M) *
              g M := by
      apply Finset.sum_congr rfl
      intro M _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ M : Grassmannian K U 2, (if L = M then 1 else 0) * g M := by
      apply Finset.sum_congr rfl
      intro M _
      rw [line_inverse_matrix K U D L M]
    _ = g L := by simp

/-- Applying the left inverse recovers every coefficient in any expansion. -/
theorem coefficient_eq_inverseCoefficient
    (D : ProjectivePlaneDesignLaws K U)
    (g : Grassmannian K U 2 → ℝ) (c : Point K U → ℝ)
    (hc : IsCoefficientExpansion K U g c) (p : Point K U) :
    c p = inverseCoefficient K U D g p := by
  classical
  calc
    c p = ∑ q : Point K U, (if p = q then 1 else 0) * c q := by simp
    _ = ∑ q : Point K U,
        (∑ L : Grassmannian K U 2,
          planeInverseWeight K U p L * planeIncidenceValue K U q L) * c q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [point_inverse_matrix K U D p q]
    _ = ∑ L : Grassmannian K U 2,
        planeInverseWeight K U p L *
          (∑ q : Point K U, c q * planeIncidenceValue K U q L) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = inverseCoefficient K U D g p := by
      unfold inverseCoefficient
      apply Finset.sum_congr rfl
      intro L _
      have hline :
          (∑ q : Point K U, c q * planeIncidenceValue K U q L) = g L := by
        simpa [planeIncidenceValue, pointIndicator] using (hc L).symm
      rw [hline]

/-- The four design counts construct the plane incidence basis. -/
theorem planeIncidenceBasis (D : ProjectivePlaneDesignLaws K U) :
    PlaneIncidenceBasis K U where
  dimension := D.dimension
  existsExpansion g := ⟨inverseCoefficient K U D g,
    inverseCoefficient_expansion K U D g⟩
  coefficientUnique g c d hc hd := by
    funext p
    exact (coefficient_eq_inverseCoefficient K U D g c hc p).trans
      (coefficient_eq_inverseCoefficient K U D g d hd p).symm

end ProjectivePlaneDesignLaws

namespace PlaneIncidenceBasis

variable [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]

/-- The canonical coefficient vector selected from the incidence basis. -/
noncomputable def coefficient (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) : Point K U → ℝ :=
  Classical.choose (B.existsExpansion g)

omit [Finite K] in
theorem coefficient_expansion (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) :
    IsCoefficientExpansion K U g (coefficient K U B g) :=
  Classical.choose_spec (B.existsExpansion g)

omit [Finite K] in
/-- Any other expansion has the canonical coefficient vector. -/
theorem eq_coefficient (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) (c : Point K U → ℝ)
    (hc : IsCoefficientExpansion K U g c) :
    c = coefficient K U B g :=
  B.coefficientUnique g c (coefficient K U B g) hc
    (coefficient_expansion K U B g)

end PlaneIncidenceBasis

/-- Regard a Boolean line coloring as a real-valued plane function. -/
def realBooleanPlaneValue (b : Grassmannian K U 2 → Bool) :
    Grassmannian K U 2 → ℝ :=
  fun L => if b L then 1 else 0

/-- Encode a real Boolean plane function as a Boolean coloring. -/
noncomputable def encodeBooleanPlaneFunction
    (g : Grassmannian K U 2 → ℝ) : Grassmannian K U 2 → Bool :=
  fun L => decide (g L = 1)

omit [Finite K] in
theorem realBooleanPlaneValue_encode
    (g : Grassmannian K U 2 → ℝ)
    (hg : IsBoolean K U g) :
    realBooleanPlaneValue K U (encodeBooleanPlaneFunction K U g) = g := by
  funext L
  rcases hg L with hzero | hone
  · simp [realBooleanPlaneValue, encodeBooleanPlaneFunction, hzero]
  · simp [realBooleanPlaneValue, encodeBooleanPlaneFunction, hone]

variable [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]

/-- A finite index for a coefficient occurring in a Boolean plane function. -/
abbrev PlanePaletteEntry :=
  (Grassmannian K U 2 → Bool) × Point K U

/-- The finite set of all canonical coefficients occurring among Boolean
functions on one projective plane. -/
noncomputable def PlaneCoefficientPalette (B : PlaneIncidenceBasis K U) : Set ℝ :=
  Set.range fun e : PlanePaletteEntry K U =>
    PlaneIncidenceBasis.coefficient K U B
      (realBooleanPlaneValue K U e.1) e.2

noncomputable local instance planeCoefficientPaletteFinite
    (B : PlaneIncidenceBasis K U) :
    Finite (PlaneCoefficientPalette K U B) :=
  Finite.of_surjective
    (fun e : PlanePaletteEntry K U =>
      ⟨PlaneIncidenceBasis.coefficient K U B
        (realBooleanPlaneValue K U e.1) e.2, ⟨e, rfl⟩⟩)
    (by
      rintro ⟨x, e, rfl⟩
      exact ⟨e, rfl⟩)

omit [Finite K] in
/-- Plane coefficient uniqueness gives the quantization statement used by
the later ambient restriction argument. -/
theorem coefficient_mem_planeCoefficientPalette
    (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) (c : Point K U → ℝ)
    (hg : IsBoolean K U g)
    (hc : IsCoefficientExpansion K U g c) (p : Point K U) :
    c p ∈ PlaneCoefficientPalette K U B := by
  let b := encodeBooleanPlaneFunction K U g
  have hdecode : realBooleanPlaneValue K U b = g :=
    realBooleanPlaneValue_encode K U g hg
  have hc' : IsCoefficientExpansion K U
      (realBooleanPlaneValue K U b) c := by
    simpa [hdecode] using hc
  have heq : c = PlaneIncidenceBasis.coefficient K U B
      (realBooleanPlaneValue K U b) :=
    PlaneIncidenceBasis.eq_coefficient K U B _ c hc'
  refine ⟨(b, p), ?_⟩
  exact (congrFun heq p).symm

omit [Finite K] in
/-- Applying the plane result to an ambient restriction quantizes the
original coefficient attached to every point of that plane. -/
theorem ambientCoefficient_mem_planeCoefficientPalette
    {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype (Point K V)] (S : Submodule K V)
    [Fintype (Point K S)] [Fintype (Grassmannian K S 2)]
    (B : PlaneIncidenceBasis K S)
    {f : Grassmannian K V 2 → ℝ} {c : Point K V → ℝ}
    (hbool : IsBoolean K V f)
    (hc : IsCoefficientExpansion K V f c) (p : Point K S) :
    c (Restriction.includePoint S p) ∈
      PlaneCoefficientPalette K S B := by
  exact coefficient_mem_planeCoefficientPalette K S B
    (Restriction.restrict S f)
    (fun q => c (Restriction.includePoint S q))
    (Restriction.isBoolean_restrict S hbool)
    (IsCoefficientExpansion.restrict K S hc) p

/-- Encode values in the finite plane palette by natural finite colors.  The
extra color makes the codomain nonempty even before proving that the palette
itself is nonempty. -/
noncomputable def planePaletteColor {ι : Type*}
    (B : PlaneIncidenceBasis K U) (c : ι → ℝ)
    (hc : ∀ i, c i ∈ PlaneCoefficientPalette K U B) :
    ι → Fin (Nat.card (PlaneCoefficientPalette K U B) + 1) :=
  fun i => (Finite.equivFin (PlaneCoefficientPalette K U B)
    ⟨c i, hc i⟩).castSucc

omit [Finite K] in
/-- The palette encoding loses no coefficient information. -/
theorem planePaletteColor_eq_iff {ι : Type*}
    (B : PlaneIncidenceBasis K U) (c : ι → ℝ)
    (hc : ∀ i, c i ∈ PlaneCoefficientPalette K U B) (i j : ι) :
    planePaletteColor K U B c hc i = planePaletteColor K U B c hc j ↔
      c i = c j := by
  constructor
  · intro h
    change (Finite.equivFin (PlaneCoefficientPalette K U B)
        ⟨c i, hc i⟩).castSucc =
      (Finite.equivFin (PlaneCoefficientPalette K U B)
        ⟨c j, hc j⟩).castSucc at h
    have hfin := Fin.castSucc_injective _ h
    have hpalette :
        (⟨c i, hc i⟩ : PlaneCoefficientPalette K U B) = ⟨c j, hc j⟩ :=
      (Finite.equivFin (PlaneCoefficientPalette K U B)).injective hfin
    exact congrArg Subtype.val hpalette
  · intro h
    exact congrArg Fin.castSucc (congrArg
      (Finite.equivFin (PlaneCoefficientPalette K U B)) (Subtype.ext h))

omit [Finite K] in
/-- The exact finite-color consequence consumed by the homogeneous-reference
subspace step: projective Ramsey makes any palette-valued coefficient function
constant on all points of a sufficiently large `m`-subspace. -/
theorem exists_coefficientMonochromaticSubspace
    (hRamsey : ProjectiveRamsey.Statement K)
    (B : PlaneIncidenceBasis K U) (m : ℕ) :
    ∃ n : ℕ, ∀ (c : Point K (Fin n → K) → ℝ)
      (_hc : ∀ p, c p ∈ PlaneCoefficientPalette K U B),
      ∃ W : Submodule K (Fin n → K), Module.finrank K W = m ∧
        ∀ p q : Point K (Fin n → K),
          p.submodule ≤ W → q.submodule ≤ W → c p = c q := by
  obtain ⟨n, hn⟩ := hRamsey
    (Nat.card (PlaneCoefficientPalette K U B) + 1) m
    (Nat.zero_lt_succ _)
  refine ⟨n, fun c hc => ?_⟩
  obtain ⟨W, hW, a, hmono⟩ :=
    hn (planePaletteColor K U B c hc)
  refine ⟨W, hW, fun p q hp hq => ?_⟩
  apply (planePaletteColor_eq_iff K U B c hc p q).mp
  exact (hmono p hp).trans (hmono q hq).symm

end GrassmannDegreeOne.GeneralQ
