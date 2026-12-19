import GrassmannDegreeOne.Restriction
import Lean.Elab.Tactic.Omega

/-!
# Duality for finite Grassmann schemes

For a finite-dimensional vector space, annihilators identify `k`-subspaces
with codimension-`k` subspaces of the dual.  This file develops the
linear-algebraic and Boolean parts of the DOT duality argument and isolates
the remaining coordinate-span calculation in `DualityTransportLaws`.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- Annihilator duality on fixed-dimensional subspaces. -/
noncomputable def annihilatorGrassmannianEquiv [FiniteDimensional K V]
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n) :
    Grassmannian K V k ≃
      Grassmannian K (Module.Dual K V) (n - k) where
  toFun W := ⟨W.1.dualAnnihilator, by
    have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W.1
    rw [W.2, hn] at hdim
    omega⟩
  invFun Φ := ⟨Φ.1.dualCoannihilator, by
    have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ.1
    rw [Φ.2, hn] at hdim
    omega⟩
  left_inv W := by
    apply Subtype.ext
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv Φ := by
    apply Subtype.ext
    exact Subspace.dualCoannihilator_dualAnnihilator_eq

@[simp] theorem annihilatorGrassmannianEquiv_apply
    [FiniteDimensional K V] (n k : ℕ) (hn : Module.finrank K V = n)
    (hk : k ≤ n) (W : Grassmannian K V k) :
    (annihilatorGrassmannianEquiv K V n k hn hk W).1 =
      W.1.dualAnnihilator :=
  rfl

@[simp] theorem annihilatorGrassmannianEquiv_symm_apply
    [FiniteDimensional K V] (n k : ℕ) (hn : Module.finrank K V = n)
    (hk : k ≤ n)
    (Φ : Grassmannian K (Module.Dual K V) (n - k)) :
    ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ).1 =
      Φ.1.dualCoannihilator :=
  rfl

/-- A projective covector belongs to `W⁰` exactly when `W` lies in its
kernel hyperplane. -/
theorem covector_mem_dualAnnihilator_iff (r : Covector K V)
    (W : Submodule K V) :
    memSubspace K (Module.Dual K V) r W.dualAnnihilator ↔
      W ≤ r.submodule.dualCoannihilator := by
  unfold memSubspace
  exact Submodule.le_dualAnnihilator_iff_le_dualCoannihilator

/-- Under annihilator duality, a point coordinate on the dual scheme is the
corresponding hyperplane coordinate on the original scheme. -/
theorem dual_pointIndicator_eq_hyperplaneIndicator
    [FiniteDimensional K V] (n k : ℕ) (hn : Module.finrank K V = n)
    (hk : k ≤ n) (r : Covector K V) (W : Grassmannian K V k) :
    pointIndicator K (Module.Dual K V) r
        (annihilatorGrassmannianEquiv K V n k hn hk W) =
      hyperplaneIndicator K V r W := by
  classical
  simp only [pointIndicator, hyperplaneIndicator,
    annihilatorGrassmannianEquiv_apply]
  exact if_congr (covector_mem_dualAnnihilator_iff K V r (W.1)) rfl rfl

/-- Pull a function across an equivalence of Grassmannians. -/
def transportGrassmannFunction {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k l : ℕ} (e : Grassmannian K M k ≃ Grassmannian K N l)
    (f : Grassmannian K M k → ℝ) : Grassmannian K N l → ℝ :=
  fun Φ ↦ f (e.symm Φ)

@[simp] theorem transportGrassmannFunction_apply {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k l : ℕ} (e : Grassmannian K M k ≃ Grassmannian K N l)
    (f : Grassmannian K M k → ℝ) (Φ : Grassmannian K N l) :
    transportGrassmannFunction K e f Φ = f (e.symm Φ) :=
  rfl

theorem transportGrassmannFunction_isBoolean_iff {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k l : ℕ} (e : Grassmannian K M k ≃ Grassmannian K N l)
    (f : Grassmannian K M k → ℝ) :
    IsBoolean K N (transportGrassmannFunction K e f) ↔ IsBoolean K M f := by
  constructor
  · intro h W
    simpa using h (e W)
  · intro h Φ
    exact h (e.symm Φ)

@[simp] theorem transportGrassmannFunction_roundtrip {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {k l : ℕ} (e : Grassmannian K M k ≃ Grassmannian K N l)
    (f : Grassmannian K M k → ℝ) :
    transportGrassmannFunction K e.symm
      (transportGrassmannFunction K e f) = f := by
  funext W
  simp [transportGrassmannFunction]

/-- Transporting an original hyperplane coordinate gives the corresponding
point coordinate on the dual Grassmannian. -/
theorem transport_hyperplaneIndicator
    [FiniteDimensional K V] (n k : ℕ) (hn : Module.finrank K V = n)
    (hk : k ≤ n) (r : Covector K V) :
    transportGrassmannFunction K
        (annihilatorGrassmannianEquiv K V n k hn hk)
        (hyperplaneIndicator K V r) =
      pointIndicator K (Module.Dual K V) r := by
  funext Φ
  let W := (annihilatorGrassmannianEquiv K V n k hn hk).symm Φ
  have h := dual_pointIndicator_eq_hyperplaneIndicator K V n k hn hk r W
  simpa [W, transportGrassmannFunction] using h.symm

/-- The dual version of a degree-one expansion, indexed by projective
hyperplanes rather than projective points. -/
def HasHyperplaneDegreeOne [Fintype (Covector K V)] {k : ℕ}
    (f : Grassmannian K V k → ℝ) : Prop :=
  ∃ c : Covector K V → ℝ, ∀ W,
    f W = ∑ r, c r * hyperplaneIndicator K V r W

/-- Annihilator transport turns point expansions on the dual scheme exactly
into hyperplane expansions on the original scheme. -/
theorem transport_hasDegreeOne_iff_hasHyperplaneDegreeOne
    [FiniteDimensional K V] [Fintype (Covector K V)]
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n)
    (f : Grassmannian K V k → ℝ) :
    HasDegreeOne K (Module.Dual K V)
        (transportGrassmannFunction K
          (annihilatorGrassmannianEquiv K V n k hn hk) f) ↔
      HasHyperplaneDegreeOne K V f := by
  let e := annihilatorGrassmannianEquiv K V n k hn hk
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun W ↦ ?_⟩
    calc
      f W = transportGrassmannFunction K e f (e W) := by
        simp [transportGrassmannFunction]
      _ = ∑ r, c r * pointIndicator K (Module.Dual K V) r (e W) :=
        hc (e W)
      _ = ∑ r, c r * hyperplaneIndicator K V r W := by
        apply Finset.sum_congr rfl
        intro r _
        rw [dual_pointIndicator_eq_hyperplaneIndicator K V n k hn hk r W]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun Φ ↦ ?_⟩
    let W := e.symm Φ
    calc
      transportGrassmannFunction K e f Φ = f W := by
        rfl
      _ = ∑ r, c r * hyperplaneIndicator K V r W := hc W
      _ = ∑ r, c r * pointIndicator K (Module.Dual K V) r Φ := by
        apply Finset.sum_congr rfl
        intro r _
        have hcoord :=
          dual_pointIndicator_eq_hyperplaneIndicator K V n k hn hk r W
        simpa [W, e] using congrArg (fun x : ℝ ↦ c r * x) hcoord.symm

/-- Coordinatewise obligations implying equality of the point-indicator and
hyperplane-indicator spans. -/
structure PointHyperplaneCoordinateLaws
    [Fintype (Point K V)] [Fintype (Covector K V)] (k : ℕ) : Prop where
  point_as_hyperplane : ∀ p : Point K V,
    HasHyperplaneDegreeOne K V (pointIndicator K V p : Grassmannian K V k → ℝ)
  hyperplane_as_point : ∀ r : Covector K V,
    HasDegreeOne K V (hyperplaneIndicator K V r : Grassmannian K V k → ℝ)

/-- The single projective-design count needed in one ambient space: every
hyperplane coordinate belongs to the point-coordinate span. -/
structure HyperplaneCoordinateLaw [Fintype (Point K V)] (k : ℕ) : Prop where
  hyperplane_as_point : ∀ r : Covector K V,
    HasDegreeOne K V (hyperplaneIndicator K V r : Grassmannian K V k → ℝ)

/-- The two numerical identities in the standard projective-design proof.
For a finite field these constants are `[k]_q` and `q^(k-1)`. -/
noncomputable def pointOutsideHyperplaneTerm {k : ℕ}
    (p : Point K V) (r : Covector K V) (W : Grassmannian K V k) : ℝ := by
  classical
  exact if ¬Incident K V p r then pointIndicator K V p W else 0

structure HyperplaneDesignCountLaw [Fintype (Point K V)] (k : ℕ) where
  pointCount : ℝ
  outsideCount : ℝ
  pointCount_ne_zero : pointCount ≠ 0
  outsideCount_ne_zero : outsideCount ≠ 0
  total_points : ∀ W : Grassmannian K V k,
    (∑ p : Point K V, pointIndicator K V p W) = pointCount
  points_outside_hyperplane : ∀ (r : Covector K V)
      (W : Grassmannian K V k),
    (∑ p : Point K V,
      pointOutsideHyperplaneTerm K V p r W) =
        outsideCount * (1 - hyperplaneIndicator K V r W)

/-- The two projective counts give an explicit point-coordinate expansion of
every hyperplane indicator. -/
theorem hyperplaneCoordinateLaw_of_designCounts
    [Fintype (Point K V)] (k : ℕ)
    (counts : HyperplaneDesignCountLaw K V k) :
    HyperplaneCoordinateLaw K V k where
  hyperplane_as_point r := by
    classical
    refine ⟨fun p ↦
      counts.pointCount⁻¹ -
        if ¬Incident K V p r then counts.outsideCount⁻¹ else 0,
      fun W ↦ ?_⟩
    calc
      hyperplaneIndicator K V r W =
          counts.pointCount⁻¹ * counts.pointCount -
            counts.outsideCount⁻¹ *
              (counts.outsideCount *
                (1 - hyperplaneIndicator K V r W)) := by
        field_simp [counts.pointCount_ne_zero, counts.outsideCount_ne_zero] ;
          ring
      _ = counts.pointCount⁻¹ *
            (∑ p : Point K V, pointIndicator K V p W) -
          counts.outsideCount⁻¹ *
            (∑ p : Point K V,
              pointOutsideHyperplaneTerm K V p r W) := by
        rw [counts.total_points W, counts.points_outside_hyperplane r W]
      _ = ∑ p : Point K V,
          (counts.pointCount⁻¹ -
            if ¬Incident K V p r then counts.outsideCount⁻¹ else 0) *
              pointIndicator K V p W := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hpr : ¬Incident K V p r
        · simp [pointOutsideHyperplaneTerm, hpr]
          ring
        · simp [pointOutsideHyperplaneTerm, hpr]

/-- Coordinatewise span containment in both directions extends to arbitrary
finite linear combinations. -/
theorem hyperplaneDegreeOne_iff_degreeOne_of_coordinateLaws
    [Fintype (Point K V)] [Fintype (Covector K V)] (k : ℕ)
    (laws : PointHyperplaneCoordinateLaws K V k)
    (f : Grassmannian K V k → ℝ) :
    HasHyperplaneDegreeOne K V f ↔ HasDegreeOne K V f := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    choose d hd using laws.hyperplane_as_point
    refine ⟨fun p ↦ ∑ r, c r * d r p, fun W ↦ ?_⟩
    rw [hc]
    simp_rw [hd]
    calc
      (∑ r, c r * ∑ p, d r p * pointIndicator K V p W) =
          ∑ r, ∑ p, (c r * d r p) * pointIndicator K V p W := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = ∑ p, ∑ r, (c r * d r p) * pointIndicator K V p W :=
        Finset.sum_comm
      _ = ∑ p, (∑ r, c r * d r p) * pointIndicator K V p W := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_mul]
  · rintro ⟨c, hc⟩
    choose d hd using laws.point_as_hyperplane
    refine ⟨fun r ↦ ∑ p, c p * d p r, fun W ↦ ?_⟩
    rw [hc]
    simp_rw [hd]
    calc
      (∑ p, c p * ∑ r, d p r * hyperplaneIndicator K V r W) =
          ∑ p, ∑ r, (c p * d p r) * hyperplaneIndicator K V r W := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = ∑ r, ∑ p, (c p * d p r) * hyperplaneIndicator K V r W :=
        Finset.sum_comm
      _ = ∑ r, (∑ p, c p * d p r) * hyperplaneIndicator K V r W := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_mul]

/-- Constructor-level data sufficient to transport all eight trivial forms.
The intended `toDual` swaps point and hyperplane constructors and preserves
complementation and the two mixed constructors. -/
structure TrivialFormTransportData {k l : ℕ}
    (e : Grassmannian K V k ≃
      Grassmannian K (Module.Dual K V) l) where
  toDual : TrivialForm K V k → TrivialForm K (Module.Dual K V) l
  eval_toDual : ∀ t,
    transportGrassmannFunction K e
        (TrivialForm.eval (𝔽 := K) (V := V) t) =
      TrivialForm.eval (𝔽 := K) (V := Module.Dual K V) (toDual t)
  surjective : Function.Surjective toDual

/-- A surjective constructor map commuting with evaluation gives the full
triviality transport law. -/
theorem transport_isTrivial_iff_of_trivialFormTransportData {k l : ℕ}
    (e : Grassmannian K V k ≃
      Grassmannian K (Module.Dual K V) l)
    (data : TrivialFormTransportData K V e)
    (f : Grassmannian K V k → ℝ) :
    IsTrivial K (Module.Dual K V) (transportGrassmannFunction K e f) ↔
      IsTrivial K V f := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := data.surjective s
    refine ⟨t, ?_⟩
    calc
      f = transportGrassmannFunction K e.symm
          (transportGrassmannFunction K e f) :=
        (transportGrassmannFunction_roundtrip K e f).symm
      _ = transportGrassmannFunction K e.symm
          (TrivialForm.eval (𝔽 := K) (V := Module.Dual K V)
            (data.toDual t)) :=
        congrArg (transportGrassmannFunction K e.symm) hs
      _ = TrivialForm.eval (𝔽 := K) (V := V) t := by
        have h := congrArg (transportGrassmannFunction K e.symm)
          (data.eval_toDual t)
        simpa using h.symm
  · rintro ⟨t, rfl⟩
    exact ⟨data.toDual t, data.eval_toDual t⟩

/-- A linear equivalence induces an equivalence of projective spaces. -/
noncomputable def projectivizationLinearEquiv {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) : Point K M ≃ Point K N where
  toFun := Projectivization.map (e : M →ₗ[K] N) e.injective
  invFun := Projectivization.map (e.symm : N →ₗ[K] M) e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
        exact ⟨1, by simp⟩
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
        exact ⟨1, by simp⟩

/-- A projective point of `V`, regarded as the projective covector on `V*`
given by evaluation. -/
noncomputable def evaluationProjectiveEquiv [FiniteDimensional K V] :
    Point K V ≃ Covector K (Module.Dual K V) :=
  projectivizationLinearEquiv K (Module.evalEquiv K V)

/-- The sole double-dual geometric identity needed for the explicit trivial
form swap.  It says that the kernel of evaluation at `p` is the annihilator
of the line represented by `p`. -/
structure DoubleDualGeometryLaw [FiniteDimensional K V] : Prop where
  evaluation_dualCoannihilator : ∀ p : Point K V,
    (evaluationProjectiveEquiv K V p).submodule.dualCoannihilator =
      p.submodule.dualAnnihilator

/-- Evaluation maps the projective line represented by `p` onto the
projective line represented by evaluation at `p`. -/
theorem evaluationProjectiveEquiv_submodule [FiniteDimensional K V]
    (p : Point K V) :
    (evaluationProjectiveEquiv K V p).submodule =
      p.submodule.map (Module.Dual.eval K V) := by
  induction p using Projectivization.ind with
  | h v hv =>
      change
        (Projectivization.map (Module.evalEquiv K V).toLinearMap
          (Module.evalEquiv K V).injective (Projectivization.mk K v hv)).submodule =
          (Projectivization.mk K v hv).submodule.map (Module.Dual.eval K V)
      rw [Projectivization.map_mk, Projectivization.submodule_mk]
      change K ∙ (Module.Dual.eval K V) v =
        (Projectivization.mk K v hv).submodule.map (Module.Dual.eval K V)
      simp [Projectivization.submodule_mk, Submodule.map_span]

/-- The elementary double-dual identity needed by trivial-form transport. -/
theorem doubleDualGeometryLaw [FiniteDimensional K V] :
    DoubleDualGeometryLaw K V where
  evaluation_dualCoannihilator p := by
    rw [evaluationProjectiveEquiv_submodule K V p,
      ← Subspace.dualAnnihilator_dualAnnihilator_eq_map p.submodule]
    exact Subspace.dualAnnihilator_dualCoannihilator_eq

theorem incident_swap_of_doubleDualGeometryLaw [FiniteDimensional K V]
    (law : DoubleDualGeometryLaw K V) (p : Point K V) (r : Covector K V) :
    Incident K V p r ↔
      Incident K (Module.Dual K V) r (evaluationProjectiveEquiv K V p) := by
  unfold Incident
  rw [law.evaluation_dualCoannihilator p]
  exact Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.symm

/-- Under annihilator transport, an original point coordinate becomes the
hyperplane coordinate represented by evaluation at that point. -/
theorem transport_pointIndicator_of_doubleDualGeometryLaw
    [FiniteDimensional K V] (law : DoubleDualGeometryLaw K V)
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n)
    (p : Point K V) :
    transportGrassmannFunction K
        (annihilatorGrassmannianEquiv K V n k hn hk)
        (pointIndicator K V p) =
      hyperplaneIndicator K (Module.Dual K V)
        (evaluationProjectiveEquiv K V p) := by
  classical
  funext Φ
  let W := (annihilatorGrassmannianEquiv K V n k hn hk).symm Φ
  have hiff : memSubspace K V p W.1 ↔
      Φ.1 ≤ (evaluationProjectiveEquiv K V p).submodule.dualCoannihilator := by
    rw [law.evaluation_dualCoannihilator p]
    change p.submodule ≤ Φ.1.dualCoannihilator ↔
      Φ.1 ≤ p.submodule.dualAnnihilator
    exact Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.symm
  simp only [transportGrassmannFunction, pointIndicator, hyperplaneIndicator]
  rw [if_congr hiff rfl rfl]

/-- The hyperplane count in `V` and in `V*` supplies both directions of the
point/hyperplane coordinate-span equality in `V`. -/
theorem pointHyperplaneCoordinateLaws_of_dual
    [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n)
    (hprimal : HyperplaneCoordinateLaw K V k)
    (hdual : HyperplaneCoordinateLaw K (Module.Dual K V) (n - k)) :
    PointHyperplaneCoordinateLaws K V k where
  hyperplane_as_point := hprimal.hyperplane_as_point
  point_as_hyperplane p := by
    apply (transport_hasDegreeOne_iff_hasHyperplaneDegreeOne K V
      n k hn hk (pointIndicator K V p)).mp
    rw [transport_pointIndicator_of_doubleDualGeometryLaw K V
      (doubleDualGeometryLaw K V) n k hn hk p]
    exact hdual.hyperplane_as_point (evaluationProjectiveEquiv K V p)

/-- Swap the eight trivial-form constructors through annihilator duality. -/
noncomputable def dualTrivialForm [FiniteDimensional K V]
    (law : DoubleDualGeometryLaw K V) {k l : ℕ} :
    TrivialForm K V k → TrivialForm K (Module.Dual K V) l
  | .zero => .zero
  | .one => .one
  | .point p => .hyperplane (evaluationProjectiveEquiv K V p)
  | .pointComplement p =>
      .hyperplaneComplement (evaluationProjectiveEquiv K V p)
  | .hyperplane r => .point r
  | .hyperplaneComplement r => .pointComplement r
  | .pointHyperplane p r h =>
      .pointHyperplane r (evaluationProjectiveEquiv K V p)
        (fun h' ↦ h ((incident_swap_of_doubleDualGeometryLaw K V law p r).mpr h'))
  | .pointHyperplaneComplement p r h =>
      .pointHyperplaneComplement r (evaluationProjectiveEquiv K V p)
        (fun h' ↦ h ((incident_swap_of_doubleDualGeometryLaw K V law p r).mpr h'))

theorem dualTrivialForm_eval [FiniteDimensional K V]
    (law : DoubleDualGeometryLaw K V)
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n)
    (t : TrivialForm K V k) :
    transportGrassmannFunction K
        (annihilatorGrassmannianEquiv K V n k hn hk)
        (TrivialForm.eval (𝔽 := K) (V := V) t) =
      TrivialForm.eval (𝔽 := K) (V := Module.Dual K V)
        (dualTrivialForm K V law t :
        TrivialForm K (Module.Dual K V) (n - k)) := by
  funext Φ
  cases t with
  | zero => rfl
  | one => rfl
  | point p =>
      exact congrFun
        (transport_pointIndicator_of_doubleDualGeometryLaw K V law
          n k hn hk p) Φ
  | pointComplement p =>
      have h := congrFun
        (transport_pointIndicator_of_doubleDualGeometryLaw K V law
          n k hn hk p) Φ
      have h' : pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          hyperplaneIndicator K (Module.Dual K V)
            (evaluationProjectiveEquiv K V p) Φ := by
        simpa only [transportGrassmannFunction] using h
      change 1 - pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
        1 - hyperplaneIndicator K (Module.Dual K V)
          (evaluationProjectiveEquiv K V p) Φ
      exact congrArg (fun x : ℝ ↦ 1 - x) h'
  | hyperplane r =>
      exact congrFun (transport_hyperplaneIndicator K V n k hn hk r) Φ
  | hyperplaneComplement r =>
      have h := congrFun (transport_hyperplaneIndicator K V n k hn hk r) Φ
      have h' : hyperplaneIndicator K V r
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          pointIndicator K (Module.Dual K V) r Φ := by
        simpa only [transportGrassmannFunction] using h
      change 1 - hyperplaneIndicator K V r
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
        1 - pointIndicator K (Module.Dual K V) r Φ
      exact congrArg (fun x : ℝ ↦ 1 - x) h'
  | pointHyperplane p r hnonincident =>
      have hp := congrFun
        (transport_pointIndicator_of_doubleDualGeometryLaw K V law
          n k hn hk p) Φ
      have hr := congrFun (transport_hyperplaneIndicator K V n k hn hk r) Φ
      have hp' : pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          hyperplaneIndicator K (Module.Dual K V)
            (evaluationProjectiveEquiv K V p) Φ := by
        simpa only [transportGrassmannFunction] using hp
      have hr' : hyperplaneIndicator K V r
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          pointIndicator K (Module.Dual K V) r Φ := by
        simpa only [transportGrassmannFunction] using hr
      change pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) +
          hyperplaneIndicator K V r
            ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
        pointIndicator K (Module.Dual K V) r Φ +
          hyperplaneIndicator K (Module.Dual K V)
            (evaluationProjectiveEquiv K V p) Φ
      rw [hp', hr']
      ring
  | pointHyperplaneComplement p r hnonincident =>
      have hp := congrFun
        (transport_pointIndicator_of_doubleDualGeometryLaw K V law
          n k hn hk p) Φ
      have hr := congrFun (transport_hyperplaneIndicator K V n k hn hk r) Φ
      have hp' : pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          hyperplaneIndicator K (Module.Dual K V)
            (evaluationProjectiveEquiv K V p) Φ := by
        simpa only [transportGrassmannFunction] using hp
      have hr' : hyperplaneIndicator K V r
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
          pointIndicator K (Module.Dual K V) r Φ := by
        simpa only [transportGrassmannFunction] using hr
      change 1 - pointIndicator K V p
          ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) -
          hyperplaneIndicator K V r
            ((annihilatorGrassmannianEquiv K V n k hn hk).symm Φ) =
        1 - pointIndicator K (Module.Dual K V) r Φ -
          hyperplaneIndicator K (Module.Dual K V)
            (evaluationProjectiveEquiv K V p) Φ
      rw [hp', hr']
      ring

/-- Explicit constructor swapping is onto. -/
theorem dualTrivialForm_surjective [FiniteDimensional K V]
    (law : DoubleDualGeometryLaw K V) {k l : ℕ} :
    Function.Surjective
      (dualTrivialForm K V law :
        TrivialForm K V k → TrivialForm K (Module.Dual K V) l) := by
  intro t
  cases t with
  | zero => exact ⟨TrivialForm.zero, rfl⟩
  | one => exact ⟨TrivialForm.one, rfl⟩
  | point r => exact ⟨TrivialForm.hyperplane r, rfl⟩
  | pointComplement r => exact ⟨TrivialForm.hyperplaneComplement r, rfl⟩
  | hyperplane s =>
      exact ⟨TrivialForm.point ((evaluationProjectiveEquiv K V).symm s), by
        simp [dualTrivialForm]⟩
  | hyperplaneComplement s =>
      exact ⟨TrivialForm.pointComplement ((evaluationProjectiveEquiv K V).symm s), by
        simp [dualTrivialForm]⟩
  | pointHyperplane r s h =>
      let p := (evaluationProjectiveEquiv K V).symm s
      have h' : ¬Incident K V p r := by
        intro hpr
        apply h
        simpa [p] using
          (incident_swap_of_doubleDualGeometryLaw K V law p r).mp hpr
      exact ⟨TrivialForm.pointHyperplane p r h', by
        simp [dualTrivialForm, p]⟩
  | pointHyperplaneComplement r s h =>
      let p := (evaluationProjectiveEquiv K V).symm s
      have h' : ¬Incident K V p r := by
        intro hpr
        apply h
        simpa [p] using
          (incident_swap_of_doubleDualGeometryLaw K V law p r).mp hpr
      exact ⟨TrivialForm.pointHyperplaneComplement p r h', by
        simp [dualTrivialForm, p]⟩

noncomputable def explicitTrivialFormTransportData
    [FiniteDimensional K V] (law : DoubleDualGeometryLaw K V)
    (n k : ℕ) (hn : Module.finrank K V = n) (hk : k ≤ n) :
    TrivialFormTransportData K V
      (annihilatorGrassmannianEquiv K V n k hn hk) where
  toDual := dualTrivialForm K V law
  eval_toDual := dualTrivialForm_eval K V law n k hn hk
  surjective := dualTrivialForm_surjective K V law

/-- The remaining finite-projective coordinate calculation for DOT duality.

The point-coordinate identity above proves the transport from dual point
coordinates to original hyperplane coordinates.  The remaining degree-one
field says that hyperplane and point coordinates span the same functions;
one proves it by expressing every hyperplane indicator as an affine linear
combination of point indicators, using the constant number of points of a
subspace outside a hyperplane.
The constructor transport swaps point and hyperplane constructors (and the
two mixed constructors) through annihilator duality.  The
positive-dimension and positive-codimension hypotheses are essential for the
point-coordinate definition of degree one: at dimension zero all point
indicators vanish. -/
structure DualityTransportLaws [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n) where
  primalDesignCounts : HyperplaneDesignCountLaw K V k
  dualDesignCounts :
    HyperplaneDesignCountLaw K (Module.Dual K V) (n - k)

/-- Once the two coordinate-span laws are available, DOT is invariant under
interchanging dimension and codimension. -/
theorem isDOT_iff_of_dualityTransportLaws [FiniteDimensional K V]
    [Fintype (Point K V)] [Fintype (Point K (Module.Dual K V))]
    (n k : ℕ) (hn : Module.finrank K V = n)
    (hkpos : 0 < k) (hklt : k < n)
    (laws : DualityTransportLaws K V n k hn hkpos hklt) :
    IsDOT K V k ↔ IsDOT K (Module.Dual K V) (n - k) := by
  let e := annihilatorGrassmannianEquiv K V n k hn hklt.le
  let coordinateLaws := pointHyperplaneCoordinateLaws_of_dual K V
    n k hn hklt.le
      (hyperplaneCoordinateLaw_of_designCounts K V k laws.primalDesignCounts)
      (hyperplaneCoordinateLaw_of_designCounts K (Module.Dual K V) (n - k)
        laws.dualDesignCounts)
  let trivialData : TrivialFormTransportData K V e :=
    explicitTrivialFormTransportData K V (doubleDualGeometryLaw K V)
      n k hn hklt.le
  constructor
  · intro hDOT g hgbool hgdegree
    let f : Grassmannian K V k → ℝ :=
      transportGrassmannFunction K e.symm g
    have hfbool : IsBoolean K V f :=
      (transportGrassmannFunction_isBoolean_iff K
        e.symm g).2 hgbool
    have hround : transportGrassmannFunction K e f = g := by
      simpa [f] using transportGrassmannFunction_roundtrip K e.symm g
    have hfdegree : HasDegreeOne K V f := by
      apply (hyperplaneDegreeOne_iff_degreeOne_of_coordinateLaws K V k
        coordinateLaws f).mp
      apply (transport_hasDegreeOne_iff_hasHyperplaneDegreeOne K V
        n k hn hklt.le f).mp
      simpa [e, hround] using hgdegree
    have hftrivial := hDOT f hfbool hfdegree
    have ht := (transport_isTrivial_iff_of_trivialFormTransportData K V e
      trivialData f).2 hftrivial
    rw [hround] at ht
    exact ht
  · intro hDOT f hfbool hfdegree
    let g := transportGrassmannFunction K e f
    have hgbool : IsBoolean K (Module.Dual K V) g :=
      (transportGrassmannFunction_isBoolean_iff K e f).2 hfbool
    have hgdegree : HasDegreeOne K (Module.Dual K V) g :=
      (transport_hasDegreeOne_iff_hasHyperplaneDegreeOne K V
        n k hn hklt.le f).2
        ((hyperplaneDegreeOne_iff_degreeOne_of_coordinateLaws K V k
          coordinateLaws f).2 hfdegree)
    have hgtrivial := hDOT g hgbool hgdegree
    exact (transport_isTrivial_iff_of_trivialFormTransportData K V e
      trivialData f).1 hgtrivial

end GrassmannDegreeOne
