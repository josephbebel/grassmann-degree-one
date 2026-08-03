import GrassmannDegreeOne.ProjectiveRamsey
import GrassmannDegreeOne.Restriction
import Mathlib.Data.Finite.Set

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

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (U : Type*) [AddCommGroup U] [Module K U]

/-- A specified point-coefficient expansion. -/
def IsCoefficientExpansion [Fintype (Point K U)] {k : ℕ}
    (g : Grassmannian K U k → ℝ) (c : Point K U → ℝ) : Prop :=
  ∀ L, g L = ∑ p, c p * pointIndicator K U p L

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

namespace PlaneIncidenceBasis

variable [Fintype (Point K U)] [Fintype (Grassmannian K U 2)]

/-- The canonical coefficient vector selected from the incidence basis. -/
noncomputable def coefficient (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) : Point K U → ℝ :=
  Classical.choose (B.existsExpansion g)

theorem coefficient_expansion (B : PlaneIncidenceBasis K U)
    (g : Grassmannian K U 2 → ℝ) :
    IsCoefficientExpansion K U g (coefficient K U B g) :=
  Classical.choose_spec (B.existsExpansion g)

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
def PlaneCoefficientPalette (B : PlaneIncidenceBasis K U) : Set ℝ :=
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

/-- The exact finite-color consequence consumed by the homogeneous-reference
subspace step: projective Ramsey makes any palette-valued coefficient function
constant on all points of a sufficiently large `m`-subspace. -/
theorem exists_coefficientMonochromaticSubspace
    (hRamsey : ProjectiveRamsey.Statement K)
    (B : PlaneIncidenceBasis K U) (m : ℕ) :
    ∃ n : ℕ, ∀ (c : Point K (Fin n → K) → ℝ)
      (hc : ∀ p, c p ∈ PlaneCoefficientPalette K U B),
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
