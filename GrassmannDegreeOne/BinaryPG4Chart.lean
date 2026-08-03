import GrassmannDegreeOne.BinaryIntrinsic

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
