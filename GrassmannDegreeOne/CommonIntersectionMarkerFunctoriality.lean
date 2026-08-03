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

/-- Canonical projective covector restriction commutes with the two iterated
routes to a common intersection, provided every displayed restriction is
nonzero. -/
theorem restrictedCovector_intersectionLinearEquiv
    (W W' : Grassmannian K M n) (r : Covector K M)
    (hW : W.1.subtype.dualMap r.rep ≠ 0)
    (hW' : W'.1.subtype.dualMap r.rep ≠ 0)
    (hI : (leftIntersection K M W W').subtype.dualMap
      (restrictedCovector K M W.1 r hW).rep ≠ 0)
    (hI' : (rightIntersection K M W W').subtype.dualMap
      (restrictedCovector K M W'.1 r hW').rep ≠ 0) :
    restrictedCovector K W.1 (leftIntersection K M W W')
        (restrictedCovector K M W.1 r hW) hI =
      pullCovector (intersectionLinearEquiv (𝔽 := K) (V := M) W W')
        (restrictedCovector K W'.1 (rightIntersection K M W W')
          (restrictedCovector K M W'.1 r hW') hI') := by
  let s := restrictedCovector K M W.1 r hW
  let t := restrictedCovector K M W'.1 r hW'
  let dL := (leftIntersection K M W W').subtype.dualMap
    (W.1.subtype.dualMap r.rep)
  let dR := (rightIntersection K M W W').subtype.dualMap
    (W'.1.subtype.dualMap r.rep)
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K
    (W.1.subtype.dualMap r.rep) hW
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K
    (W'.1.subtype.dualMap r.rep) hW'
  have ha' : (a : K) • W.1.subtype.dualMap r.rep = s.rep := by
    simpa only [s, restrictedCovector, Units.smul_def] using ha
  have hb' : (b : K) • W'.1.subtype.dualMap r.rep = t.rep := by
    simpa only [t, restrictedCovector, Units.smul_def] using hb
  have hleft : (leftIntersection K M W W').subtype.dualMap s.rep =
      (a : K) • dL := by
    rw [← ha', LinearMap.map_smul]
  have hright : (rightIntersection K M W W').subtype.dualMap t.rep =
      (b : K) • dR := by
    rw [← hb', LinearMap.map_smul]
  change Projectivization.mk K
      ((leftIntersection K M W W').subtype.dualMap s.rep) hI =
    pullCovector (intersectionLinearEquiv (𝔽 := K) (V := M) W W')
      (Projectivization.mk K
        ((rightIntersection K M W W').subtype.dualMap t.rep) hI')
  rw [pullCovector, Projectivization.map_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨(a : K) * (b : K)⁻¹, ?_⟩
  rw [hleft, hright, LinearMap.map_smul]
  have hd := dualMap_intersectionLinearEquiv_iterated K W W' r.rep
  have hd' : dL =
      (intersectionLinearEquiv (𝔽 := K) (V := M) W W').dualMap dR := by
    simpa [dL, dR] using hd
  apply LinearMap.ext
  intro x
  change ((a : K) * (b : K)⁻¹) *
      ((b : K) *
        ((intersectionLinearEquiv (𝔽 := K) (V := M) W W').dualMap dR) x) =
      (a : K) * dL x
  rw [← congrArg (fun φ : Module.Dual K
    (leftIntersection K M W W') => φ x) hd']
  calc
    (a : K) * (b : K)⁻¹ * ((b : K) * dL x) =
        (a : K) * (((b : K)⁻¹ * (b : K)) * dL x) := by ring
    _ = (a : K) * dL x := by
      rw [inv_mul_cancel₀ b.ne_zero, one_mul]

/-- Equality of nonzero projective restrictions on the two intersection
models gives an actual unit proportionality equation on their common ambient
vectors. -/
theorem exists_covectorOverlapRatio_of_restrictedCovector_eq
    (W W' : Grassmannian K M n) (s : Covector K W.1)
    (t : Covector K W'.1)
    (hs : (leftIntersection K M W W').subtype.dualMap s.rep ≠ 0)
    (ht : (rightIntersection K M W W').subtype.dualMap t.rep ≠ 0)
    (heq : restrictedCovector K W.1 (leftIntersection K M W W') s hs =
      pullCovector (intersectionLinearEquiv (𝔽 := K) (V := M) W W')
        (restrictedCovector K W'.1 (rightIntersection K M W W') t ht)) :
    ∃ a : Kˣ, ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
      s.rep ⟨x, hxW⟩ = (a : K) • t.rep ⟨x, hxW'⟩ := by
  unfold restrictedCovector at heq
  rw [pullCovector, Projectivization.map_mk] at heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 heq
  have hcne : c ≠ 0 := by
    intro hzero
    subst c
    simp at hc
    exact hs hc.symm
  let a : Kˣ := Units.mk0 c hcne
  refine ⟨a, fun x hxW hxW' => ?_⟩
  have happ := LinearMap.congr_fun hc
    (⟨⟨x, hxW⟩, ⟨hxW, hxW'⟩⟩ : leftIntersection K M W W')
  simpa [a, intersectionLinearEquiv, LinearMap.dualMap_apply] using happ.symm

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
