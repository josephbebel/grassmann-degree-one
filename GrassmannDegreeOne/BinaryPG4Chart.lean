import GrassmannDegreeOne.BinaryIntrinsic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Free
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
  constructor
  · intro v hv
    apply dotProduct_eq_zero v
    intro w
    simpa [binaryDotForm] using hv w
  · intro v hv
    apply dotProduct_eq_zero v
    intro w
    simpa [binaryDotForm, dotProduct_comm] using hv w

def planeAnnihilator (H : Plane4) : Submodule (ZMod 2) V4 :=
  binaryDotForm.orthogonal H.1

theorem planeAnnihilator_finrank (H : Plane4) :
    Module.finrank (ZMod 2) (planeAnnihilator H) = 1 := by
  unfold planeAnnihilator
  rw [LinearMap.BilinForm.finrank_orthogonal binaryDotForm_nondegenerate]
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
    rw [LinearMap.BilinForm.finrank_orthogonal binaryDotForm_nondegenerate, hW]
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

/-! ## Line annihilators -/

def lineAnnihilator (L : Line4) : Submodule (ZMod 2) V4 :=
  binaryDotForm.orthogonal L.1

theorem lineAnnihilator_finrank (L : Line4) :
    Module.finrank (ZMod 2) (lineAnnihilator L) = 2 := by
  unfold lineAnnihilator
  rw [LinearMap.BilinForm.finrank_orthogonal binaryDotForm_nondegenerate, L.2]
  norm_num [V4]

noncomputable def lineAnnihilatorBasis (L : Line4) :
    Module.Basis (Fin 2) (ZMod 2) (lineAnnihilator L) :=
  Module.finBasisOfFinrankEq (ZMod 2) (lineAnnihilator L)
    (lineAnnihilator_finrank L)

noncomputable def lineNormal (L : Line4) (i : Fin 2) : V4 :=
  (lineAnnihilatorBasis L i).1

theorem lineNormal_ne_zero (L : Line4) (i : Fin 2) : lineNormal L i ≠ 0 := by
  intro h
  have hb := (lineAnnihilatorBasis L).ne_zero i
  apply hb
  apply Subtype.ext
  exact h

theorem lineNormals_ne (L : Line4) : lineNormal L 0 ≠ lineNormal L 1 := by
  intro h
  have h' : lineAnnihilatorBasis L 0 = lineAnnihilatorBasis L 1 := by
    apply Subtype.ext
    exact h
  have hb := (lineAnnihilatorBasis L).injective h'
  norm_num at hb

noncomputable def lineNormalIndex (L : Line4) (i : Fin 2) : PG4Index :=
  nonzeroVectorIndex ⟨lineNormal L i, lineNormal_ne_zero L i⟩

theorem lineNormalIndices_ne (L : Line4) :
    lineNormalIndex L 0 ≠ lineNormalIndex L 1 := by
  intro h
  have hv := nonzeroVectorIndex_bijective.1 h
  have hv' : lineNormal L 0 = lineNormal L 1 :=
    congrArg (fun v : NonzeroV4 ↦ v.1) hv
  exact lineNormals_ne L hv'

noncomputable def rawEncodedLineOfIntrinsic (L : Line4) : EncodedLine :=
  ⟨(lineNormalIndex L 0, lineNormalIndex L 1), lineNormalIndices_ne L⟩

private theorem encodedLine_pairCode_injective :
    Function.Injective EncodedLine.pairCode := by
  intro L M hcode
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · dsimp only [EncodedLine.pairCode] at hcode ⊢
    have hL₁ := L.1.1.isLt
    have hL₂ := L.1.2.isLt
    have hM₁ := M.1.1.isLt
    have hM₂ := M.1.2.isLt
    omega
  · dsimp only [EncodedLine.pairCode] at hcode ⊢
    have hL₁ := L.1.1.isLt
    have hL₂ := L.1.2.isLt
    have hM₁ := M.1.1.isLt
    have hM₂ := M.1.2.isLt
    omega

/-- Choose a representative of least base-15 pair code among the finite
set of ordered pairs defining the same geometric line. -/
private theorem canonicalRepresentative_exists (L : EncodedLine) :
    ∃ C : CanonicalEncodedLine, C.points = L.points := by
  let candidates : Finset EncodedLine :=
    Finset.univ.filter fun M ↦ M.points = L.points
  have hnonempty : candidates.Nonempty := by
    refine ⟨L, ?_⟩
    simp [candidates]
  obtain ⟨C, hCmem, hCmin⟩ :=
    Finset.exists_min_image candidates EncodedLine.pairCode hnonempty
  have hCpoints : C.points = L.points :=
    (Finset.mem_filter.mp hCmem).2
  have hCcanonical : C.IsCanonical := by
    intro M hMpoints
    apply hCmin M
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ M, hMpoints.trans hCpoints⟩
  exact ⟨⟨C, hCcanonical⟩, hCpoints⟩

/-- Every ordered-pair encoding has a unique least-code representative of
the same geometric line. -/
theorem canonicalRepresentative_existsUnique (L : EncodedLine) :
    ∃! C : CanonicalEncodedLine, C.points = L.points := by
  obtain ⟨C, hC⟩ := canonicalRepresentative_exists L
  refine ⟨C, hC, ?_⟩
  intro D hD
  apply Subtype.ext
  apply encodedLine_pairCode_injective
  apply le_antisymm
  · exact D.2 C.1 (hC.trans hD.symm)
  · exact C.2 D.1 (hD.trans hC.symm)

noncomputable def canonicalizeEncodedLine (L : EncodedLine) :
    CanonicalEncodedLine :=
  Classical.choose (canonicalRepresentative_existsUnique L)

theorem canonicalizeEncodedLine_points (L : EncodedLine) :
    (canonicalizeEncodedLine L).points = L.points :=
  (Classical.choose_spec (canonicalRepresentative_existsUnique L)).1

noncomputable def decodedNonzeroVector (i : PG4Index) : NonzeroV4 :=
  nonzeroVectorEquivIndex.symm i

@[simp] theorem nonzeroVectorIndex_decodedNonzeroVector (i : PG4Index) :
    nonzeroVectorIndex (decodedNonzeroVector i) = i :=
  nonzeroVectorEquivIndex.apply_symm_apply i

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (zmod2_eq_one_of_ne_zero a ha)

private theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  exact ZMod.neg_eq_self_mod_two a

noncomputable def encodedLineNormal (L : EncodedLine) (i : Fin 2) : V4 :=
  ![(decodedNonzeroVector L.1.1).1, (decodedNonzeroVector L.1.2).1] i

private theorem encodedLineNormals_ne (L : EncodedLine) :
    encodedLineNormal L 0 ≠ encodedLineNormal L 1 := by
  intro h
  apply L.2
  rw [← nonzeroVectorIndex_decodedNonzeroVector L.1.1,
    ← nonzeroVectorIndex_decodedNonzeroVector L.1.2]
  congr 1
  apply Subtype.ext
  simpa [encodedLineNormal] using h

private theorem encodedLineNormals_linearIndependent (L : EncodedLine) :
    LinearIndependent (ZMod 2) (encodedLineNormal L) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • encodedLineNormal L 0 +
      g 1 • encodedLineNormal L 1 = 0 := by
    simpa only [Fin.sum_univ_two] using hg
  rcases zmod2_eq_zero_or_one (g 0) with h₀ | h₀ <;>
    rcases zmod2_eq_zero_or_one (g 1) with h₁ | h₁
  · fin_cases i <;> assumption
  · have hz : encodedLineNormal L 1 = 0 := by
      simpa [h₀, h₁] using hsum
    apply False.elim
    apply (decodedNonzeroVector L.1.2).2
    simpa [encodedLineNormal] using hz
  · have hz : encodedLineNormal L 0 = 0 := by
      simpa [h₀, h₁] using hsum
    apply False.elim
    apply (decodedNonzeroVector L.1.1).2
    simpa [encodedLineNormal] using hz
  · have heq : encodedLineNormal L 0 = encodedLineNormal L 1 := by
      have hneg : encodedLineNormal L 0 = -encodedLineNormal L 1 :=
        eq_neg_of_add_eq_zero_left (by simpa [h₀, h₁] using hsum)
      rw [show -encodedLineNormal L 1 = encodedLineNormal L 1 by
        funext j
        change -(encodedLineNormal L 1 j) = encodedLineNormal L 1 j
        exact zmod2_neg_eq_self (encodedLineNormal L 1 j)] at hneg
      exact hneg
    exact (encodedLineNormals_ne L heq).elim

noncomputable def encodedLineNormalSpan (L : EncodedLine) :
    Submodule (ZMod 2) V4 :=
  Submodule.span (ZMod 2) (Set.range (encodedLineNormal L))

theorem encodedLineNormalSpan_finrank (L : EncodedLine) :
    Module.finrank (ZMod 2) (encodedLineNormalSpan L) = 2 := by
  unfold encodedLineNormalSpan
  rw [finrank_span_eq_card (encodedLineNormals_linearIndependent L)]
  norm_num

noncomputable def encodedLineToIntrinsic (C : CanonicalEncodedLine) : Line4 :=
  ⟨encodedLineNormalSpan C.1, encodedLineNormalSpan_finrank C.1⟩

private theorem pg4Incident_decodedNonzeroVector (p r : PG4Index) :
    pg4Incident p r = true ↔
      binaryDotForm (decodedNonzeroVector r).1
        (decodedNonzeroVector p).1 = 0 := by
  change pg4Incident p r = true ↔
    (decodedNonzeroVector r).1 ⬝ᵥ (decodedNonzeroVector p).1 = 0
  rw [dotProduct_comm]
  simpa only [nonzeroVectorIndex_decodedNonzeroVector] using
      (pg4Incident_nonzeroVectorIndex
        (decodedNonzeroVector p) (decodedNonzeroVector r))

private theorem index_mem_canonicalLine_iff_mem_orthogonal
    (C : CanonicalEncodedLine) (p : PG4Index) :
    p ∈ C.points ↔
      (decodedNonzeroVector p).1 ∈
        binaryDotForm.orthogonal (encodedLineNormalSpan C.1) := by
  simp only [CanonicalEncodedLine.points, EncodedLine.points, pg4LinePoints,
    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    pg4Incident_decodedNonzeroVector]
  constructor
  · rintro ⟨h₀, h₁⟩ n hn
    refine Submodule.span_induction (p := fun n _ ↦
      binaryDotForm n (decodedNonzeroVector p).1 = 0) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa [encodedLineNormal] using h₀
      · simpa [encodedLineNormal] using h₁
    · simp
    · intro x y hx hy hxzero hyzero
      simp [hxzero, hyzero]
    · intro a x hx hxzero
      simp [hxzero]
  · intro hp
    constructor
    · simpa [encodedLineNormal] using
        hp _ (Submodule.subset_span (Set.mem_range_self 0))
    · simpa [encodedLineNormal] using
        hp _ (Submodule.subset_span (Set.mem_range_self 1))

theorem encodedLineToIntrinsic_injective :
    Function.Injective encodedLineToIntrinsic := by
  intro C D hCD
  have hspan : encodedLineNormalSpan C.1 = encodedLineNormalSpan D.1 :=
    congrArg Subtype.val hCD
  have hpoints : C.points = D.points := by
    ext p
    rw [index_mem_canonicalLine_iff_mem_orthogonal,
      index_mem_canonicalLine_iff_mem_orthogonal, hspan]
  apply Subtype.ext
  apply encodedLine_pairCode_injective
  apply le_antisymm
  · exact C.2 D.1 hpoints.symm
  · exact D.2 C.1 hpoints

noncomputable def intrinsicLineIndex (L : Line4) : CanonicalEncodedLine :=
  canonicalizeEncodedLine (rawEncodedLineOfIntrinsic L)

theorem normalizedPoint_mem_line_iff (p : Point4) (L : Line4) :
    GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 ↔
      normalizedPointIndex p ∈ (intrinsicLineIndex L).points := by
  unfold intrinsicLineIndex
  rw [canonicalizeEncodedLine_points]
  unfold GrassmannDegreeOne.memSubspace rawEncodedLineOfIntrinsic
  unfold EncodedLine.points pg4LinePoints
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  simp only [normalizedPointIndex, lineNormalIndex,
    pg4Incident_nonzeroVectorIndex]
  constructor
  · intro hpL
    have hpRep : normalizedPointVector p ∈ p.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self _
    constructor
    · exact (lineAnnihilatorBasis L 0).2 (normalizedPointVector p) (hpL hpRep)
    · exact (lineAnnihilatorBasis L 1).2 (normalizedPointVector p) (hpL hpRep)
  · rintro ⟨h₀, h₁⟩
    have h₀' : binaryDotForm (lineNormal L 0) (normalizedPointVector p) = 0 :=
      binaryDotForm_isRefl _ _ (by simpa [binaryDotForm] using h₀)
    have h₁' : binaryDotForm (lineNormal L 1) (normalizedPointVector p) = 0 :=
      binaryDotForm_isRefl _ _ (by simpa [binaryDotForm] using h₁)
    have hrep : normalizedPointVector p ∈
        binaryDotForm.orthogonal (lineAnnihilator L) := by
      intro w hw
      let b := lineAnnihilatorBasis L
      let w' : lineAnnihilator L := ⟨w, hw⟩
      have hw_sum := congrArg Subtype.val (b.sum_repr w')
      have hb0 : binaryDotForm (b 0).1 (normalizedPointVector p) = 0 := by
        simpa [b, lineNormal] using h₀'
      have hb1 : binaryDotForm (b 1).1 (normalizedPointVector p) = 0 := by
        simpa [b, lineNormal] using h₁'
      change binaryDotForm w'.1 (normalizedPointVector p) = 0
      rw [← hw_sum]
      simp only [Fin.sum_univ_two]
      simp [hb0, hb1]
    have hdouble := LinearMap.BilinForm.orthogonal_orthogonal
      binaryDotForm_nondegenerate binaryDotForm_isRefl L.1
    change p.submodule ≤ L.1
    rw [Projectivization.submodule_eq, ← hdouble]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hrep)

theorem intrinsicLineIndex_injective : Function.Injective intrinsicLineIndex := by
  intro L M hLM
  apply Subtype.ext
  apply le_antisymm
  · intro x hxL
    by_cases hx : x = 0
    · subst x; exact M.1.zero_mem
    · let p : Point4 := Projectivization.mk (ZMod 2) x hx
      have hpL : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p L.1 := by
        dsimp [p]
        unfold GrassmannDegreeOne.memSubspace
        rw [Projectivization.submodule_mk]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
      have hpM := (normalizedPoint_mem_line_iff p M).2 (by
        rw [← hLM]
        exact (normalizedPoint_mem_line_iff p L).1 hpL)
      have hpRep : normalizedPointVector p ∈ p.submodule := by
        rw [Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self _
      have hxrep := normalizedPointVector_mk x hx
      exact hxrep ▸ hpM hpRep
  · intro x hxM
    by_cases hx : x = 0
    · subst x; exact L.1.zero_mem
    · let p : Point4 := Projectivization.mk (ZMod 2) x hx
      have hpM : GrassmannDegreeOne.memSubspace (ZMod 2) V4 p M.1 := by
        dsimp [p]
        unfold GrassmannDegreeOne.memSubspace
        rw [Projectivization.submodule_mk]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM)
      have hpL := (normalizedPoint_mem_line_iff p L).2 (by
        rw [hLM]
        exact (normalizedPoint_mem_line_iff p M).1 hpM)
      have hpRep : normalizedPointVector p ∈ p.submodule := by
        rw [Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self _
      have hxrep := normalizedPointVector_mk x hx
      exact hxrep ▸ hpL hpRep

def IntrinsicLineIndexBijective : Prop := Function.Bijective intrinsicLineIndex

theorem intrinsicLineIndex_bijective : IntrinsicLineIndexBijective := by
  letI : Finite Line4 :=
    Finite.of_injective intrinsicLineIndex intrinsicLineIndex_injective
  apply (Nat.bijective_iff_injective_and_card intrinsicLineIndex).2
  refine ⟨intrinsicLineIndex_injective, le_antisymm ?_ ?_⟩
  · exact Nat.card_le_card_of_injective intrinsicLineIndex
      intrinsicLineIndex_injective
  · exact Nat.card_le_card_of_injective encodedLineToIntrinsic
      encodedLineToIntrinsic_injective

noncomputable def intrinsicLineEquiv (h : IntrinsicLineIndexBijective) :
    Line4 ≃ CanonicalEncodedLine :=
  Equiv.ofBijective intrinsicLineIndex h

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

noncomputable def standardSubspaceChartData : SubspaceChartData where
  planeEquiv := standardPlaneEquiv
  lineEquiv := intrinsicLineEquiv intrinsicLineIndex_bijective

theorem standardSubspaceChartIncidence :
    SubspaceChartIncidence normalizedPointIndex_bijective
      standardSubspaceChartData where
  point_mem_line := by
    intro p L
    exact normalizedPoint_mem_line_iff p L
  point_mem_plane := by
    intro p H
    exact standard_point_mem_plane p H

noncomputable def standardPG4Chart : PG4Chart :=
  explicitPG4Chart normalizedPointIndex_bijective
    standardSubspaceChartData standardSubspaceChartIncidence

theorem nonemptyPG4Chart : Nonempty PG4Chart :=
  ⟨standardPG4Chart⟩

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
