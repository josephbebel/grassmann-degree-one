import GrassmannDegreeOne.BinaryIntrinsic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate chart for intrinsic `PG(3,2)`

The executable geometry numbers a nonzero binary four-vector by its usual
four-bit word minus one.  This file builds that point encoding and isolates
the two subspace-enumeration equivalences required for the complete chart.
-/

namespace GrassmannDegreeOne.Binary

open scoped BigOperators

abbrev NonzeroV4 := {v : V4 // v ≠ 0}

/-- The ordinary little-endian four-bit word of a binary vector. -/
def vectorWord (v : V4) : Fin 16 :=
  ⟨∑ i : Fin 4, (v i).val * 2 ^ i.val, by
    simp only [Fin.sum_univ_four]
    norm_num
    have h₀ : (v 0).val ≤ 1 := Nat.le_of_lt_succ (v 0).isLt
    have h₁ : (v 1).val ≤ 1 := Nat.le_of_lt_succ (v 1).isLt
    have h₂ : (v 2).val ≤ 1 := Nat.le_of_lt_succ (v 2).isLt
    have h₃ : (v 3).val ≤ 1 := Nat.le_of_lt_succ (v 3).isLt
    omega⟩

/-- The bit word vanishes exactly on the zero vector.  This is a 16-case
certificate, kept separate from the projective and subspace charts. -/
theorem vectorWord_eq_zero_iff (v : V4) : vectorWord v = 0 ↔ v = 0 := by
  native_decide +revert

def nonzeroVectorIndex (v : NonzeroV4) : PG4Index :=
  ⟨(vectorWord v.1).val - 1, by
    have hpos : 0 < (vectorWord v.1).val := by
      have hn : vectorWord v.1 ≠ 0 := by
        intro h
        exact v.2 ((vectorWord_eq_zero_iff v.1).mp h)
      omega
    have hlt := (vectorWord v.1).isLt
    omega⟩

/-- The four-bit numbering is a bijection between nonzero vectors and the
15 executable point indices. -/
theorem nonzeroVectorIndex_bijective : Function.Bijective nonzeroVectorIndex := by
  unfold Function.Bijective Function.Injective Function.Surjective
  native_decide

noncomputable def nonzeroVectorEquivIndex : NonzeroV4 ≃ PG4Index :=
  Equiv.ofBijective nonzeroVectorIndex nonzeroVectorIndex_bijective

/-- Candidate point map obtained from the unique nonzero representative of
a projective point. -/
noncomputable def normalizedPointIndex (p : Point4) : PG4Index :=
  nonzeroVectorIndex ⟨normalizedPointVector p, normalizedPointVector_ne_zero p⟩

/-- Structural projective obligation: over `ZMod 2`, normalized
representatives give a bijection because the only unit is one. -/
def NormalizedPointIndexBijective : Prop :=
  Function.Bijective normalizedPointIndex

private theorem zmod2_unit_eq_one (a : (ZMod 2)ˣ) : a = 1 := by
  native_decide +revert

theorem normalizedPointVector_mk (v : V4) (hv : v ≠ 0) :
    normalizedPointVector (Projectivization.mk (ZMod 2) v hv) = v := by
  let p : Point4 := Projectivization.mk (ZMod 2) v hv
  have hmk : Projectivization.mk (ZMod 2) (normalizedPointVector p)
      (normalizedPointVector_ne_zero p) = Projectivization.mk (ZMod 2) v hv :=
    mk_normalizedPointVector p
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2)
    (normalizedPointVector p) v (normalizedPointVector_ne_zero p) hv).mp hmk
  rw [zmod2_unit_eq_one a] at ha
  simpa [p] using ha.symm

theorem normalizedPointIndex_bijective : NormalizedPointIndexBijective := by
  constructor
  · intro p q hpq
    have hv := nonzeroVectorIndex_bijective.1 hpq
    have hv' : normalizedPointVector p = normalizedPointVector q :=
      congrArg Subtype.val hv
    have hmk : Projectivization.mk (ZMod 2) (normalizedPointVector p)
        (normalizedPointVector_ne_zero p) =
        Projectivization.mk (ZMod 2) (normalizedPointVector q)
          (normalizedPointVector_ne_zero q) := by
      apply (Projectivization.mk_eq_mk_iff (ZMod 2)
        (normalizedPointVector p) (normalizedPointVector q)
        (normalizedPointVector_ne_zero p) (normalizedPointVector_ne_zero q)).2
      exact ⟨1, by simpa [hv']⟩
    exact (mk_normalizedPointVector p).symm.trans
      (hmk.trans (mk_normalizedPointVector q))
  · intro i
    obtain ⟨v, hv⟩ := nonzeroVectorIndex_bijective.2 i
    refine ⟨Projectivization.mk (ZMod 2) v.1 v.2, ?_⟩
    unfold normalizedPointIndex
    have hrep := normalizedPointVector_mk v.1 v.2
    simpa [hrep] using hv

/-! ## Plane normals -/

/-- The standard coordinate dot product on the binary four-space. -/
def binaryDotForm : LinearMap.BilinForm (ZMod 2) V4 :=
  dotProductBilin (ZMod 2) (ZMod 2)

theorem binaryDotForm_isRefl : binaryDotForm.IsRefl := by
  intro v w hvw
  simpa [binaryDotForm, dotProduct_comm] using hvw

theorem binaryDotForm_nondegenerate : binaryDotForm.Nondegenerate := by
  intro v hv
  apply dotProduct_eq_zero v
  intro w
  simpa [binaryDotForm] using hv w

def planeAnnihilator (H : Plane4) : Submodule (ZMod 2) V4 :=
  binaryDotForm.orthogonal H.1

theorem planeAnnihilator_finrank (H : Plane4) :
    Module.finrank (ZMod 2) (planeAnnihilator H) = 1 := by
  unfold planeAnnihilator
  rw [LinearMap.BilinForm.finrank_orthogonal binaryDotForm_nondegenerate
    binaryDotForm_isRefl]
  rw [H.2]
  norm_num [V4]

/-- A chosen nonzero vector in the one-dimensional annihilator.  Over F2 it
is in fact the unique such vector. -/
noncomputable def planeNormalData (H : Plane4) :
    {v : planeAnnihilator H // v ≠ 0} := by
  letI : Nontrivial (planeAnnihilator H) :=
    Module.nontrivial_of_finrank_pos (R := ZMod 2) (by
      rw [planeAnnihilator_finrank H]
      norm_num)
  exact ⟨Classical.choose (exists_ne (0 : planeAnnihilator H)),
    Classical.choose_spec (exists_ne (0 : planeAnnihilator H))⟩

noncomputable def planeNormal (H : Plane4) : V4 :=
  (planeNormalData H).1.1

theorem planeNormal_ne_zero (H : Plane4) : planeNormal H ≠ 0 := by
  intro h
  apply (planeNormalData H).2
  apply Subtype.ext
  exact h

theorem planeNormal_mem_annihilator (H : Plane4) :
    planeNormal H ∈ planeAnnihilator H :=
  (planeNormalData H).1.2

theorem planeAnnihilator_eq_span_normal (H : Plane4) :
    (ZMod 2) ∙ planeNormal H = planeAnnihilator H := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_singleton_le_iff_mem]
    exact planeNormal_mem_annihilator H
  · rw [planeAnnihilator_finrank H,
      finrank_span_singleton (planeNormal_ne_zero H)]

private theorem zmod2_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  native_decide +revert

/-- A one-space over F2 has exactly one nonzero vector. -/
theorem planeAnnihilator_nonzero_unique (H : Plane4)
    (w : planeAnnihilator H) (hw : w ≠ 0) :
    w = (planeNormalData H).1 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
    (planeAnnihilator_finrank H) (planeNormalData H).2 w
  have ha₀ : a ≠ 0 := by
    intro ha₀
    subst a
    simp at ha
    exact hw ha.symm
  rw [zmod2_eq_one_of_ne_zero a ha₀] at ha
  simpa using ha.symm

noncomputable def planeNormalIndex (H : Plane4) : PG4Index :=
  nonzeroVectorIndex ⟨planeNormal H, planeNormal_ne_zero H⟩

theorem planeNormalIndex_injective : Function.Injective planeNormalIndex := by
  intro H K hHK
  have hn := nonzeroVectorIndex_bijective.1 hHK
  have hn' : planeNormal H = planeNormal K := congrArg Subtype.val hn
  apply Subtype.ext
  have hH := LinearMap.BilinForm.orthogonal_orthogonal
    binaryDotForm_nondegenerate binaryDotForm_isRefl H.1
  have hK := LinearMap.BilinForm.orthogonal_orthogonal
    binaryDotForm_nondegenerate binaryDotForm_isRefl K.1
  rw [← hH, ← hK]
  change binaryDotForm.orthogonal (planeAnnihilator H) =
    binaryDotForm.orthogonal (planeAnnihilator K)
  rw [← planeAnnihilator_eq_span_normal H,
    ← planeAnnihilator_eq_span_normal K, hn']

/-- Forward half of point-plane incidence for the normal encoding. -/
theorem point_mem_plane_implies_dot_zero (p : Point4) (H : Plane4)
    (hpH : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1) :
    dotProduct (normalizedPointVector p) (planeNormal H) = 0 := by
  have hpRep : normalizedPointVector p ∈ p.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  exact planeNormal_mem_annihilator H (normalizedPointVector p) (hpH hpRep)

theorem dot_zero_implies_point_mem_plane (p : Point4) (H : Plane4)
    (hdot : dotProduct (normalizedPointVector p) (planeNormal H) = 0) :
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 := by
  have hnormal : binaryDotForm (planeNormal H) (normalizedPointVector p) = 0 :=
    binaryDotForm_isRefl _ _ (by simpa [binaryDotForm] using hdot)
  have hrep : normalizedPointVector p ∈
      binaryDotForm.orthogonal (planeAnnihilator H) := by
    intro w hw
    rw [← planeAnnihilator_eq_span_normal H] at hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change binaryDotForm (a • planeNormal H) (normalizedPointVector p) = 0
    simp [hnormal]
  have hdouble := LinearMap.BilinForm.orthogonal_orthogonal
    binaryDotForm_nondegenerate binaryDotForm_isRefl H.1
  change p.submodule ≤ H.1
  rw [Projectivization.submodule_eq, ← hdouble]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hrep)

/-- The executable incidence predicate is exactly vanishing of the standard
dot product.  This is a fixed 15-by-15 certificate. -/
theorem pg4Incident_nonzeroVectorIndex (v w : NonzeroV4) :
    pg4Incident (nonzeroVectorIndex v) (nonzeroVectorIndex w) = true ↔
      dotProduct v.1 w.1 = 0 := by
  native_decide +revert

theorem point_mem_plane_implies_incident (p : Point4) (H : Plane4)
    (hpH : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1) :
    pg4Incident (normalizedPointIndex p) (planeNormalIndex H) = true := by
  apply (pg4Incident_nonzeroVectorIndex
    ⟨normalizedPointVector p, normalizedPointVector_ne_zero p⟩
    ⟨planeNormal H, planeNormal_ne_zero H⟩).2
  exact point_mem_plane_implies_dot_zero p H hpH

theorem point_mem_plane_iff_incident (p : Point4) (H : Plane4) :
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 ↔
      pg4Incident (normalizedPointIndex p) (planeNormalIndex H) = true := by
  unfold normalizedPointIndex planeNormalIndex
  rw [pg4Incident_nonzeroVectorIndex
    ⟨normalizedPointVector p, normalizedPointVector_ne_zero p⟩
    ⟨planeNormal H, planeNormal_ne_zero H⟩]
  exact ⟨point_mem_plane_implies_dot_zero p H,
    dot_zero_implies_point_mem_plane p H⟩

/-- Remaining plane-normal bijectivity target.  Its proof is now purely
linear algebra: take orthogonal complements and use that a one-space over
F2 has a unique nonzero vector. -/
def PlaneNormalIndexBijective : Prop :=
  Function.Bijective planeNormalIndex

theorem planeNormalIndex_surjective : Function.Surjective planeNormalIndex := by
  intro i
  obtain ⟨v, hv⟩ := nonzeroVectorIndex_bijective.2 i
  let W : Submodule (ZMod 2) V4 := (ZMod 2) ∙ v.1
  have hW : Module.finrank (ZMod 2) W = 1 := by
    exact finrank_span_singleton v.2
  have hHfin : Module.finrank (ZMod 2) (binaryDotForm.orthogonal W) = 3 := by
    rw [LinearMap.BilinForm.finrank_orthogonal binaryDotForm_nondegenerate
      binaryDotForm_isRefl, hW]
    norm_num [V4]
  let H : Plane4 := ⟨binaryDotForm.orthogonal W, hHfin⟩
  have hvAnn : v.1 ∈ planeAnnihilator H := by
    change v.1 ∈ binaryDotForm.orthogonal (binaryDotForm.orthogonal W)
    rw [LinearMap.BilinForm.orthogonal_orthogonal
      binaryDotForm_nondegenerate binaryDotForm_isRefl]
    exact Submodule.mem_span_singleton_self v.1
  have hvUnique := planeAnnihilator_nonzero_unique H ⟨v.1, hvAnn⟩ (by
    intro h
    exact v.2 (congrArg Subtype.val h))
  have hnormal : v.1 = planeNormal H := congrArg Subtype.val hvUnique
  refine ⟨H, ?_⟩
  unfold planeNormalIndex
  have hvsub : (⟨planeNormal H, planeNormal_ne_zero H⟩ : NonzeroV4) = v := by
    apply Subtype.ext
    exact hnormal.symm
  rw [hvsub]
  exact hv

theorem planeNormalIndex_bijective : PlaneNormalIndexBijective :=
  ⟨planeNormalIndex_injective, planeNormalIndex_surjective⟩

noncomputable def planeNormalEquiv (h : PlaneNormalIndexBijective) :
    Plane4 ≃ PG4Index :=
  Equiv.ofBijective planeNormalIndex h

noncomputable def standardPlaneEquiv : Plane4 ≃ PG4Index :=
  planeNormalEquiv planeNormalIndex_bijective

theorem standard_point_mem_plane (p : Point4) (H : Plane4) :
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 ↔
      pg4Incident (normalizedPointIndex p)
        (standardPlaneEquiv H) = true :=
  point_mem_plane_iff_incident p H

noncomputable def normalizedPointEquiv
    (h : NormalizedPointIndexBijective) : Point4 ≃ PG4Index :=
  Equiv.ofBijective normalizedPointIndex h

/-- The remaining finite subspace enumeration data.  Lines use the
canonical 35-element encoding; witness-oriented geometry may continue to
use arbitrary `EncodedLine`s. -/
structure SubspaceChartData where
  planeEquiv : Plane4 ≃ PG4Index
  lineEquiv : Line4 ≃ CanonicalEncodedLine

/-- Incidence verification is split from bijectivity so it can be checked in
small point-line and point-plane tables. -/
structure SubspaceChartIncidence (hpoint : NormalizedPointIndexBijective)
    (data : SubspaceChartData) : Prop where
  point_mem_line : ∀ p L,
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 ↔
      normalizedPointEquiv hpoint p ∈ (data.lineEquiv L).points
  point_mem_plane : ∀ p H,
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p H.1 ↔
      pg4Incident (normalizedPointEquiv hpoint p) (data.planeEquiv H) = true

noncomputable def explicitPG4Chart (hpoint : NormalizedPointIndexBijective)
    (data : SubspaceChartData) (hinc : SubspaceChartIncidence hpoint data) :
    PG4Chart where
  pointEquiv := normalizedPointEquiv hpoint
  planeEquiv := data.planeEquiv
  lineEquiv := data.lineEquiv
  point_mem_line := hinc.point_mem_line
  point_mem_plane := hinc.point_mem_plane

/-- Exact remaining target for completing the coordinate chart. -/
def HasExplicitPG4Chart : Prop :=
  ∃ hpoint : NormalizedPointIndexBijective,
    ∃ data : SubspaceChartData, SubspaceChartIncidence hpoint data

theorem HasExplicitPG4Chart.hasFiniteGeometryCharts
    (h : HasExplicitPG4Chart)
    (hfano : ∀ A : Plane4, Nonempty (FanoChart A)) :
    HasFiniteGeometryCharts := by
  rcases h with ⟨hpoint, data, hinc⟩
  exact ⟨⟨explicitPG4Chart hpoint data hinc⟩, hfano⟩

end GrassmannDegreeOne.Binary
