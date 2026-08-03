import GrassmannDegreeOne.RestrictionMarkerCoherence

/-! # Marker functoriality on the two common-intersection models -/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]

namespace RestrictionTable

variable {M : Type*} [AddCommGroup M] [Module K M]
variable {n : ℕ}

/-- Pulling a right-intersection point to the left model commutes with the two
routes back to the ambient space. -/
theorem includePoint_pullPoint_intersectionLinearEquiv
    (W W' : Grassmannian K M n)
    (q : Point K (rightIntersection K M W W')) :
    Restriction.includePoint W.1
        (Restriction.includePoint (leftIntersection K M W W')
          (pullPoint (intersectionLinearEquiv (𝔽 := K) (V := M) W W') q)) =
      Restriction.includePoint W'.1
        (Restriction.includePoint (rightIntersection K M W W') q) := by
  induction q using Projectivization.ind with
  | h x hx =>
      simp only [pullPoint, Restriction.includePoint,
        Projectivization.map_mk]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      exact ⟨1, by simp [intersectionLinearEquiv]⟩

/-- If an ambient point lies in both containers, its canonical representative
in the left container lies in the left subtype model of their intersection. -/
theorem containedPoint_mem_leftIntersection
    (W W' : Grassmannian K M n) (p : Point K M)
    (hpW : memSubspace K M p W.1)
    (hpW' : memSubspace K M p W'.1) :
    memSubspace K W.1 (containedPoint K M W.1 p hpW)
      (leftIntersection K M W W') := by
  let X : Grassmannian K W.1 (Module.finrank K (leftIntersection K M W W')) :=
    ⟨leftIntersection K M W W', rfl⟩
  rw [← Restriction.memSubspace_includePoint_iff W.1
    (containedPoint K M W.1 p hpW) X]
  rw [include_containedPoint K M W.1 p hpW]
  intro x hx
  exact ⟨⟨x, hpW hx⟩, ⟨hpW hx, hpW' hx⟩, rfl⟩

/-- The symmetric right-container version of
`containedPoint_mem_leftIntersection`. -/
theorem containedPoint_mem_rightIntersection
    (W W' : Grassmannian K M n) (p : Point K M)
    (hpW : memSubspace K M p W.1)
    (hpW' : memSubspace K M p W'.1) :
    memSubspace K W'.1 (containedPoint K M W'.1 p hpW')
      (rightIntersection K M W W') := by
  let X : Grassmannian K W'.1 (Module.finrank K (rightIntersection K M W W')) :=
    ⟨rightIntersection K M W W', rfl⟩
  rw [← Restriction.memSubspace_includePoint_iff W'.1
    (containedPoint K M W'.1 p hpW') X]
  rw [include_containedPoint K M W'.1 p hpW']
  intro x hx
  exact ⟨⟨x, hpW' hx⟩, ⟨hpW hx, hpW' hx⟩, rfl⟩

/-- Restricting an ambient functional first to either container and then to
its common-intersection model gives the same functional after canonical
transport to the left model. -/
theorem dualMap_intersectionLinearEquiv_iterated
    (W W' : Grassmannian K M n) (φ : Module.Dual K M) :
    (leftIntersection K M W W').subtype.dualMap
        (W.1.subtype.dualMap φ) =
      (intersectionLinearEquiv (𝔽 := K) (V := M) W W').dualMap
        ((rightIntersection K M W W').subtype.dualMap
          (W'.1.subtype.dualMap φ)) := by
  ext x
  rfl

/-- Nested canonical contained points agree across the canonical equivalence
between the left and right subtype models of an intersection. -/
theorem containedPoint_intersectionLinearEquiv
    (W W' : Grassmannian K M n) (p : Point K M)
    (hpW : memSubspace K M p W.1)
    (hpW' : memSubspace K M p W'.1)
    (hpI : memSubspace K W.1
      (containedPoint K M W.1 p hpW) (leftIntersection K M W W'))
    (hpI' : memSubspace K W'.1
      (containedPoint K M W'.1 p hpW') (rightIntersection K M W W')) :
    containedPoint K W.1 (leftIntersection K M W W')
        (containedPoint K M W.1 p hpW) hpI =
      pullPoint (intersectionLinearEquiv (𝔽 := K) (V := M) W W')
        (containedPoint K W'.1 (rightIntersection K M W W')
          (containedPoint K M W'.1 p hpW') hpI') := by
  let i : leftIntersection K M W W' →ₗ[K] M :=
    W.1.subtype.comp (leftIntersection K M W W').subtype
  have hi : Function.Injective i :=
    W.1.injective_subtype.comp
      (leftIntersection K M W W').injective_subtype
  have hmap (q : Point K (leftIntersection K M W W')) :
      Projectivization.map i hi q =
        Restriction.includePoint W.1
          (Restriction.includePoint (leftIntersection K M W W') q) := by
    induction q using Projectivization.ind with
    | h x hx => rfl
  apply Projectivization.map_injective i hi
  rw [hmap, hmap]
  change Restriction.includePoint W.1
      (Restriction.includePoint (leftIntersection K M W W') _) =
    Restriction.includePoint W.1
      (Restriction.includePoint (leftIntersection K M W W') _)
  rw [include_containedPoint K W.1 (leftIntersection K M W W')
      (containedPoint K M W.1 p hpW) hpI,
    include_containedPoint K M W.1 p hpW,
    includePoint_pullPoint_intersectionLinearEquiv K W W',
    include_containedPoint K W'.1 (rightIntersection K M W W')
      (containedPoint K M W'.1 p hpW') hpI',
    include_containedPoint K M W'.1 p hpW']

end RestrictionTable

end GrassmannDegreeOne
