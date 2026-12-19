import GrassmannDegreeOne.BinaryIntrinsic
import GrassmannDegreeOne.Restriction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate charts for intrinsic Fano planes

This file isolates the coordinate-space part of the construction of
`FanoChart A`.  Nonzero vectors of `(Fin 3 → ZMod 2)` encode the seven points.
The seven lines are the kernels of dot products with the same seven nonzero
vectors.  The resulting incidence relation is exactly the executable
`fanoIncident` relation.

The construction is first carried out in coordinates and then transported
through a basis of an arbitrary intrinsic plane.  Keeping the coordinate
package explicit makes the finite encoding, projective normalization, and
classification of two-subspaces independently reusable.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators LinearAlgebra.Projectivization

abbrev FanoField := ZMod 2
abbrev FanoSpace := Fin 3 → FanoField
abbrev CoordinateFanoPoint := Projectivization FanoField FanoSpace
abbrev CoordinateFanoLine := GrassmannDegreeOne.Grassmannian FanoField FanoSpace 2

/-- The nonzero binary triple encoded by `p + 1`. -/
def fanoVector (p : FanoPoint) : FanoSpace := fun i =>
  if Nat.testBit (p.val + 1) i.val then 1 else 0

/-- The standard dot product on binary triples. -/
def fanoDot (x y : FanoSpace) : FanoField :=
  ∑ i, x i * y i

private theorem fanoVector_ne_zero_table : ∀ p, fanoVector p ≠ 0 := by
  decide +kernel

theorem fanoVector_ne_zero (p : FanoPoint) : fanoVector p ≠ 0 :=
  fanoVector_ne_zero_table p

private theorem fanoVector_injective_table : Function.Injective fanoVector := by
  decide +kernel

theorem fanoVector_injective : Function.Injective fanoVector :=
  fanoVector_injective_table

/-- The executable Boolean incidence test is the vanishing of the binary dot
product. -/
theorem fanoDot_eq_zero_iff_incident : ∀ p r,
    fanoDot (fanoVector p) (fanoVector r) = 0 ↔
      fanoIncident p r = true := by
  decide +kernel

private theorem fano_nonzero_card :
    Fintype.card {x : FanoSpace // x ≠ 0} = 7 := by
  decide +kernel

private def fanoVectorSubtype (p : FanoPoint) : {x : FanoSpace // x ≠ 0} :=
  ⟨fanoVector p, fanoVector_ne_zero p⟩

/-- Every nonzero binary triple has a unique Fano index. -/
noncomputable def fanoVectorEquiv : FanoPoint ≃ {x : FanoSpace // x ≠ 0} :=
  Equiv.ofBijective fanoVectorSubtype <|
    (Fintype.bijective_iff_injective_and_card fanoVectorSubtype).2 ⟨
      fun p q h => fanoVector_injective (congrArg Subtype.val h),
      by simpa [fano_nonzero_card]⟩

private def nonzeroToProjective (x : {x : FanoSpace // x ≠ 0}) :
    CoordinateFanoPoint :=
  Projectivization.mk FanoField x.1 x.2

private theorem fanoField_eq_zero_or_one : ∀ a : FanoField, a = 0 ∨ a = 1 := by
  decide +kernel

private theorem nonzeroToProjective_injective :
    Function.Injective nonzeroToProjective := by
  intro x y hxy
  rcases (Projectivization.mk_eq_mk_iff' FanoField x.1 y.1 x.2 y.2).1 hxy with
    ⟨a, ha⟩
  rcases fanoField_eq_zero_or_one a with rfl | rfl
  · exfalso
    exact x.2 (by simpa using ha.symm)
  · apply Subtype.ext
    simpa using ha.symm

private theorem nonzeroToProjective_surjective :
    Function.Surjective nonzeroToProjective := by
  intro p
  exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩

/-- Over `F₂`, projective points are literally nonzero vectors, hence the
coordinate projective plane has the seven-point encoding. -/
noncomputable def coordinatePointEquiv : CoordinateFanoPoint ≃ FanoPoint :=
  (Equiv.ofBijective nonzeroToProjective
    ⟨nonzeroToProjective_injective, nonzeroToProjective_surjective⟩).symm.trans
      fanoVectorEquiv.symm

@[simp]
theorem coordinatePointEquiv_symm_apply (p : FanoPoint) :
    coordinatePointEquiv.symm p =
      Projectivization.mk FanoField (fanoVector p) (fanoVector_ne_zero p) :=
  rfl

/-- Dotting with a fixed vector is a linear functional. -/
def fanoDotLinear (y : FanoSpace) : FanoSpace →ₗ[FanoField] FanoField where
  toFun x := fanoDot x y
  map_add' x z := by
    simp [fanoDot, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [fanoDot, mul_assoc, Finset.mul_sum]

@[simp] theorem fanoDotLinear_apply (x y : FanoSpace) :
    fanoDotLinear y x = fanoDot x y := rfl

private theorem fanoVector_has_one : ∀ r, ∃ i, fanoVector r i = 1 := by
  decide +kernel

private theorem fanoDotLinear_surjective (r : FanoLine) :
    Function.Surjective (fanoDotLinear (fanoVector r)) := by
  obtain ⟨i, hi⟩ := fanoVector_has_one r
  intro a
  refine ⟨a • (Pi.single i 1 : FanoSpace), ?_⟩
  have hsingle :
      fanoDotLinear (fanoVector r) (Pi.single i 1 : FanoSpace) = fanoVector r i := by
    change Fintype.linearCombination FanoField (fanoVector r) (Pi.single i 1) =
      fanoVector r i
    simpa using
      (Fintype.linearCombination_apply_single (R := FanoField)
        (v := fanoVector r) i (1 : FanoField))
  rw [map_smul, hsingle, hi]
  simp

private theorem fanoDotLinear_ker_finrank (r : FanoLine) :
    Module.finrank FanoField (LinearMap.ker (fanoDotLinear (fanoVector r))) = 2 := by
  have hrange : LinearMap.range (fanoDotLinear (fanoVector r)) = ⊤ :=
    LinearMap.range_eq_top.mpr (fanoDotLinear_surjective r)
  have hdim := (fanoDotLinear (fanoVector r)).finrank_range_add_finrank_ker
  rw [hrange] at hdim
  have hdim' : 1 +
      Module.finrank FanoField (LinearMap.ker (fanoDotLinear (fanoVector r))) = 3 := by
    simpa [Module.finrank_fin_fun] using hdim
  omega

/-- The line with normal vector indexed by `r`. -/
def coordinateFanoLine (r : FanoLine) : CoordinateFanoLine :=
  ⟨LinearMap.ker (fanoDotLinear (fanoVector r)),
    fanoDotLinear_ker_finrank r⟩

private theorem fano_normals_separate : ∀ r s : FanoLine, r ≠ s →
    ∃ p : FanoPoint,
      (fanoDot (fanoVector p) (fanoVector r) = 0) ≠
        (fanoDot (fanoVector p) (fanoVector s) = 0) := by
  decide +kernel

theorem coordinateFanoLine_injective : Function.Injective coordinateFanoLine := by
  intro r s hrs
  by_contra hrsIndex
  obtain ⟨p, hp⟩ := fano_normals_separate r s hrsIndex
  apply hp
  have hmem : fanoVector p ∈ (coordinateFanoLine r).1 ↔
      fanoVector p ∈ (coordinateFanoLine s).1 := by rw [hrs]
  apply propext
  simpa only [coordinateFanoLine, LinearMap.mem_ker, fanoDotLinear_apply] using hmem

/-- Every linear functional on binary triples is dot product with its vector
of values on the standard coordinate vectors. -/
theorem linearFunctional_eq_fanoDot (φ : FanoSpace →ₗ[FanoField] FanoField) :
    let y : FanoSpace := fun i => φ (Pi.single i 1)
    ∀ x, fanoDot x y = φ x := by
  dsimp only
  intro x
  have hx : x = ∑ i, x i • (Pi.single i 1 : FanoSpace) :=
    pi_eq_sum_univ' x
  change (∑ i, x i * φ (Pi.single i 1 : FanoSpace)) = φ x
  calc
    (∑ i, x i * φ (Pi.single i 1 : FanoSpace)) =
        ∑ i, φ (x i • (Pi.single i 1 : FanoSpace)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = φ (∑ i, x i • (Pi.single i 1 : FanoSpace)) := by rw [map_sum]
    _ = φ x := by rw [← hx]

private theorem coordinateFanoLine_surjective :
    Function.Surjective coordinateFanoLine := by
  intro K
  have hquot : Module.finrank FanoField (FanoSpace ⧸ K.1) = 1 := by
    have hdim := K.1.finrank_quotient_add_finrank
    rw [K.2] at hdim
    have hamb : Module.finrank FanoField FanoSpace = 3 :=
      Module.finrank_fin_fun FanoField
    omega
  let b : Module.Basis (Fin 1) FanoField (FanoSpace ⧸ K.1) :=
    Module.finBasisOfFinrankEq FanoField (FanoSpace ⧸ K.1) hquot
  let qEquiv : (FanoSpace ⧸ K.1) ≃ₗ[FanoField] FanoField :=
    b.equivFun.trans (LinearEquiv.funUnique (Fin 1) FanoField FanoField)
  let φ : FanoSpace →ₗ[FanoField] FanoField := qEquiv.toLinearMap.comp K.1.mkQ
  have hφsurj : Function.Surjective φ := qEquiv.surjective.comp K.1.mkQ_surjective
  have hker : LinearMap.ker φ = K.1 := by
    apply le_antisymm
    · intro x hx
      have hqx : K.1.mkQ x = 0 := qEquiv.injective (by simpa [φ] using hx)
      simpa using hqx
    · intro x hx
      simp [φ, hx]
  let y : FanoSpace := fun i => φ (Pi.single i 1)
  have hdot : ∀ x, fanoDot x y = φ x :=
    linearFunctional_eq_fanoDot φ
  have hy : y ≠ 0 := by
    intro hy0
    obtain ⟨x, hx⟩ := hφsurj 1
    have := hdot x
    rw [hy0] at this
    simp [fanoDot, hx] at this
  obtain ⟨r, hr⟩ := fanoVectorEquiv.surjective ⟨y, hy⟩
  refine ⟨r, Subtype.ext ?_⟩
  ext x
  have hry : fanoVector r = y := congrArg Subtype.val hr
  change fanoDot x (fanoVector r) = 0 ↔ x ∈ K.1
  rw [hry, hdot, ← LinearMap.mem_ker, hker]

/-- The seven kernel lines give all two-dimensional subspaces of the
coordinate Fano plane. -/
noncomputable def coordinateLineEquiv : CoordinateFanoLine ≃ FanoLine :=
  (Equiv.ofBijective coordinateFanoLine
    ⟨coordinateFanoLine_injective, coordinateFanoLine_surjective⟩).symm

@[simp]
theorem coordinateLineEquiv_symm_apply (r : FanoLine) :
    coordinateLineEquiv.symm r = coordinateFanoLine r :=
  rfl

/-- Incidence for the canonical vector and kernel representatives. -/
theorem coordinate_fano_incidence_mk (p : FanoPoint) (r : FanoLine) :
    GrassmannDegreeOne.memSubspace FanoField FanoSpace
      (Projectivization.mk FanoField (fanoVector p) (fanoVector_ne_zero p))
      (coordinateFanoLine r).1 ↔ fanoIncident p r = true := by
  unfold GrassmannDegreeOne.memSubspace
  rw [Projectivization.submodule_mk]
  change FanoField ∙ fanoVector p ≤
      LinearMap.ker (fanoDotLinear (fanoVector r)) ↔ _
  rw [Submodule.span_le]
  simp [fanoDot_eq_zero_iff_incident]

/-- Complete incidence-preserving chart for the coordinate Fano plane. -/
theorem coordinate_fano_incidence (p : CoordinateFanoPoint)
    (L : CoordinateFanoLine) :
    GrassmannDegreeOne.memSubspace FanoField FanoSpace p L.1 ↔
      fanoIncident (coordinatePointEquiv p) (coordinateLineEquiv L) = true := by
  let p₀ := coordinatePointEquiv p
  let r₀ := coordinateLineEquiv L
  calc
    GrassmannDegreeOne.memSubspace FanoField FanoSpace p L.1 ↔
        GrassmannDegreeOne.memSubspace FanoField FanoSpace
          (coordinatePointEquiv.symm p₀) (coordinateLineEquiv.symm r₀).1 := by
      simp [p₀, r₀]
    _ ↔ fanoIncident p₀ r₀ = true := by
      simpa using coordinate_fano_incidence_mk p₀ r₀
    _ ↔ fanoIncident (coordinatePointEquiv p) (coordinateLineEquiv L) = true := by
      rfl

/-- Reusable coordinate chart package.  The intrinsic construction below
transports this package along
`(Module.finBasisOfFinrankEq _ A A.2).equivFun`. -/
structure CoordinateFanoChart where
  pointEquiv : CoordinateFanoPoint ≃ FanoPoint
  lineEquiv : CoordinateFanoLine ≃ FanoLine
  incidence : ∀ p L,
    GrassmannDegreeOne.memSubspace FanoField FanoSpace p L.1 ↔
      fanoIncident (pointEquiv p) (lineEquiv L) = true

noncomputable def canonicalCoordinateFanoChart : CoordinateFanoChart where
  pointEquiv := coordinatePointEquiv
  lineEquiv := coordinateLineEquiv
  incidence := coordinate_fano_incidence

/-! ## Transport to an intrinsic plane -/

/-- A linear equivalence induces an equivalence of projective spaces. -/
noncomputable def projectivizationEquiv {M N : Type*}
    [AddCommGroup M] [Module FanoField M]
    [AddCommGroup N] [Module FanoField N]
    (e : M ≃ₗ[FanoField] N) :
    Projectivization FanoField M ≃ Projectivization FanoField N where
  toFun := Projectivization.map
    (e : M →ₗ[FanoField] N) e.injective
  invFun := Projectivization.map
    (e.symm : N →ₗ[FanoField] M) e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        apply (Projectivization.mk_eq_mk_iff' FanoField _ _ _ _).2
        exact ⟨1, by simp⟩
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        apply (Projectivization.mk_eq_mk_iff' FanoField _ _ _ _).2
        exact ⟨1, by simp⟩

/-- A linear equivalence transports fixed-dimensional subspaces. -/
noncomputable def grassmannianEquiv {M N : Type*}
    [AddCommGroup M] [Module FanoField M]
    [AddCommGroup N] [Module FanoField N]
    (e : M ≃ₗ[FanoField] N) (k : ℕ) :
    GrassmannDegreeOne.Grassmannian FanoField M k ≃
      GrassmannDegreeOne.Grassmannian FanoField N k where
  toFun W :=
    ⟨W.1.map (e : M →ₗ[FanoField] N),
      (LinearEquiv.finrank_map_eq e W.1).trans W.2⟩
  invFun W :=
    ⟨W.1.map (e.symm : N →ₗ[FanoField] M),
      (LinearEquiv.finrank_map_eq e.symm W.1).trans W.2⟩
  left_inv W := by
    apply Subtype.ext
    change (W.1.map (e : M →ₗ[FanoField] N)).map
        (e.symm : N →ₗ[FanoField] M) = W.1
    calc
      _ = (W.1.map (e : M →ₗ[FanoField] N)).comap
          (e : M →ₗ[FanoField] N) :=
        Submodule.map_equiv_eq_comap_symm e.symm _
      _ = W.1 := Submodule.comap_map_eq_of_injective e.injective W.1
  right_inv W := by
    apply Subtype.ext
    change (W.1.map (e.symm : N →ₗ[FanoField] M)).map
        (e : M →ₗ[FanoField] N) = W.1
    calc
      _ = (W.1.map (e.symm : N →ₗ[FanoField] M)).comap
          (e.symm : N →ₗ[FanoField] M) :=
        Submodule.map_equiv_eq_comap_symm e _
      _ = W.1 := Submodule.comap_map_eq_of_injective e.symm.injective W.1

/-- Mapping both a point and a subspace by a linear equivalence preserves
incidence. -/
theorem memSubspace_projectivizationEquiv_grassmannianEquiv
    {M N : Type*}
    [AddCommGroup M] [Module FanoField M]
    [AddCommGroup N] [Module FanoField N]
    (e : M ≃ₗ[FanoField] N) (k : ℕ)
    (p : Projectivization FanoField M)
    (W : GrassmannDegreeOne.Grassmannian FanoField M k) :
    GrassmannDegreeOne.memSubspace FanoField M p W.1 ↔
      GrassmannDegreeOne.memSubspace FanoField N
        (projectivizationEquiv e p) (grassmannianEquiv e k W).1 := by
  induction p using Projectivization.ind with
  | h v hv =>
      change FanoField ∙ v ≤ W.1 ↔
        FanoField ∙ e v ≤ W.1.map (e : M →ₗ[FanoField] N)
      rw [Submodule.span_singleton_le_iff_mem,
        Submodule.span_singleton_le_iff_mem, Submodule.mem_map]
      constructor
      · intro h
        exact ⟨v, h, rfl⟩
      · rintro ⟨w, hw, h⟩
        exact e.injective h ▸ hw

/-- Two-dimensional subspaces of `A` are the same as ambient lines contained
in `A`. -/
noncomputable def lineEquivContained (A : Submodule FanoField V4) :
    GrassmannDegreeOne.Grassmannian FanoField A 2 ≃
      {L : Line4 // L.1 ≤ A} where
  toFun W :=
    ⟨GrassmannDegreeOne.Restriction.includeGrassmannian A W,
      GrassmannDegreeOne.Restriction.includeGrassmannian_le A W⟩
  invFun L :=
    ⟨L.1.1.comap A.subtype,
      (Submodule.comapSubtypeEquivOfLe L.2).finrank_eq.trans L.1.2⟩
  left_inv W := by
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective A.injective_subtype W.1
  right_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    simpa [GrassmannDegreeOne.Restriction.includeGrassmannian,
      Submodule.map_comap_subtype, inf_of_le_right L.2]

/-- A choice of coordinates on the three-dimensional vector space underlying
an intrinsic plane. -/
noncomputable def planeCoordinateEquiv (A : Plane4) : A.1 ≃ₗ[FanoField] FanoSpace :=
  (Module.finBasisOfFinrankEq FanoField A.1 A.2).equivFun

/-- Intrinsic points of `A`, first regarded as projective points of `A` and
then written in binary coordinates. -/
noncomputable def intrinsicFanoPointEquiv (A : Plane4) :
    {p : Point4 // GrassmannDegreeOne.memSubspace FanoField V4 p A.1} ≃
      FanoPoint :=
  (GrassmannDegreeOne.Restriction.pointEquivContained A.1).symm.trans
    ((projectivizationEquiv (planeCoordinateEquiv A)).trans
      coordinatePointEquiv)

/-- Intrinsic lines contained in `A`, first regarded as two-subspaces of `A`
and then written in binary coordinates. -/
noncomputable def intrinsicFanoLineEquiv (A : Plane4) :
    {L : Line4 // L.1 ≤ A.1} ≃ FanoLine :=
  (lineEquivContained A.1).symm.trans
    ((grassmannianEquiv (planeCoordinateEquiv A) 2).trans coordinateLineEquiv)

/-- The transported coordinate charts preserve ambient point-line
incidence. -/
theorem intrinsic_fano_incidence (A : Plane4)
    (p : {p : Point4 //
      GrassmannDegreeOne.memSubspace FanoField V4 p A.1})
    (L : {L : Line4 // L.1 ≤ A.1}) :
    GrassmannDegreeOne.memSubspace FanoField V4 p.1 L.1.1 ↔
      fanoIncident (intrinsicFanoPointEquiv A p)
        (intrinsicFanoLineEquiv A L) = true := by
  let q := (GrassmannDegreeOne.Restriction.pointEquivContained A.1).symm p
  let K := (lineEquivContained A.1).symm L
  let q₀ := projectivizationEquiv (planeCoordinateEquiv A) q
  let K₀ := grassmannianEquiv (planeCoordinateEquiv A) 2 K
  have hp : GrassmannDegreeOne.Restriction.includePoint A.1 q = p.1 :=
    congrArg Subtype.val
      ((GrassmannDegreeOne.Restriction.pointEquivContained A.1).apply_symm_apply p)
  have hL : GrassmannDegreeOne.Restriction.includeGrassmannian A.1 K = L.1 :=
    congrArg Subtype.val ((lineEquivContained A.1).apply_symm_apply L)
  calc
    GrassmannDegreeOne.memSubspace FanoField V4 p.1 L.1.1 ↔
        GrassmannDegreeOne.memSubspace FanoField A.1 q K.1 := by
      rw [← hp, ← hL]
      exact GrassmannDegreeOne.Restriction.memSubspace_includePoint_iff A.1 q K
    _ ↔ GrassmannDegreeOne.memSubspace FanoField FanoSpace q₀ K₀.1 :=
      memSubspace_projectivizationEquiv_grassmannianEquiv
        (planeCoordinateEquiv A) 2 q K
    _ ↔ fanoIncident (coordinatePointEquiv q₀)
          (coordinateLineEquiv K₀) = true :=
      coordinate_fano_incidence q₀ K₀
    _ ↔ fanoIncident (intrinsicFanoPointEquiv A p)
          (intrinsicFanoLineEquiv A L) = true := by
      rfl

/-- Every intrinsic plane in `PG(3,2)` admits the required Fano chart. -/
noncomputable def intrinsicFanoChart (A : Plane4) : FanoChart A where
  pointEquiv := intrinsicFanoPointEquiv A
  lineEquiv := intrinsicFanoLineEquiv A
  incidence := intrinsic_fano_incidence A

theorem fanoChart_nonempty (A : Plane4) : Nonempty (FanoChart A) :=
  ⟨intrinsicFanoChart A⟩

end GrassmannDegreeOne.Binary
