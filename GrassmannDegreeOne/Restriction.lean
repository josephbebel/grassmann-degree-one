import GrassmannDegreeOne.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Restrictions and degree-one triviality

This file sets up the basis-free language needed for the restriction argument.
Hyperplane coordinates are indexed by projective covectors, rather than by
vectors through a chosen dot product.  On a coordinate space a nondegenerate
bilinear form identifies projective points with projective covectors.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

/-- Projective hyperplanes are most naturally parametrized by nonzero linear
functionals, modulo scaling. -/
abbrev Covector := Projectivization 𝔽 (Module.Dual 𝔽 V)

/-- A point lies in the hyperplane represented by a projective covector. -/
def Incident (p : Point 𝔽 V) (r : Covector 𝔽 V) : Prop :=
  p.submodule ≤ r.submodule.dualCoannihilator

/-- The indicator that a subspace is contained in the hyperplane represented
by `r`.  This is the basis-free version of the paper's `y_r`. -/
noncomputable def hyperplaneIndicator {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) : ℝ :=
  @ite ℝ (W.1 ≤ r.submodule.dualCoannihilator) (Classical.dec _) 1 0

/-- The eight standard forms of trivial Boolean degree-one functions.

The last two constructors carry the nonincidence assumption which ensures that
the point and hyperplane indicators cannot simultaneously equal one.
-/
inductive TrivialForm (k : ℕ) where
  | zero
  | one
  | point (p : Point 𝔽 V)
  | pointComplement (p : Point 𝔽 V)
  | hyperplane (r : Covector 𝔽 V)
  | hyperplaneComplement (r : Covector 𝔽 V)
  | pointHyperplane (p : Point 𝔽 V) (r : Covector 𝔽 V)
      (nonincident : ¬ Incident 𝔽 V p r)
  | pointHyperplaneComplement (p : Point 𝔽 V) (r : Covector 𝔽 V)
      (nonincident : ¬ Incident 𝔽 V p r)

namespace TrivialForm

/-- Evaluate a trivial form on the Grassmannian. -/
noncomputable def eval {k : ℕ} :
    TrivialForm 𝔽 V k → Grassmannian 𝔽 V k → ℝ
  | zero => fun _ => 0
  | one => fun _ => 1
  | point p => pointIndicator 𝔽 V p
  | pointComplement p => fun W => 1 - pointIndicator 𝔽 V p W
  | hyperplane r => hyperplaneIndicator 𝔽 V r
  | hyperplaneComplement r => fun W => 1 - hyperplaneIndicator 𝔽 V r W
  | pointHyperplane p r _ =>
      fun W => pointIndicator 𝔽 V p W + hyperplaneIndicator 𝔽 V r W
  | pointHyperplaneComplement p r _ =>
      fun W => 1 - pointIndicator 𝔽 V p W - hyperplaneIndicator 𝔽 V r W

/-- Complementation permutes the eight trivial forms. -/
def complement {k : ℕ} : TrivialForm 𝔽 V k → TrivialForm 𝔽 V k
  | zero => one
  | one => zero
  | point p => pointComplement p
  | pointComplement p => point p
  | hyperplane r => hyperplaneComplement r
  | hyperplaneComplement r => hyperplane r
  | pointHyperplane p r h => pointHyperplaneComplement p r h
  | pointHyperplaneComplement p r h => pointHyperplane p r h

@[simp]
theorem eval_complement {k : ℕ} (t : TrivialForm 𝔽 V k)
    (W : Grassmannian 𝔽 V k) :
    eval (𝔽 := 𝔽) (V := V) (complement (𝔽 := 𝔽) (V := V) t) W =
      1 - eval (𝔽 := 𝔽) (V := V) t W := by
  cases t <;> simp [complement, eval] <;> ring

/-- Every standard trivial form is Boolean. -/
theorem isBoolean_eval {k : ℕ} (t : TrivialForm 𝔽 V k) :
    IsBoolean 𝔽 V (t.eval) := by
  classical
  intro W
  cases t with
  | zero => exact Or.inl rfl
  | one => exact Or.inr rfl
  | point p =>
      by_cases hp : memSubspace 𝔽 V p W.1 <;>
        simp [eval, pointIndicator, hp]
  | pointComplement p =>
      by_cases hp : memSubspace 𝔽 V p W.1 <;>
        simp [eval, pointIndicator, hp]
  | hyperplane r =>
      by_cases hr : W.1 ≤ r.submodule.dualCoannihilator <;>
        simp [eval, hyperplaneIndicator, hr]
  | hyperplaneComplement r =>
      by_cases hr : W.1 ≤ r.submodule.dualCoannihilator <;>
        simp [eval, hyperplaneIndicator, hr]
  | pointHyperplane p r h =>
      by_cases hp : memSubspace 𝔽 V p W.1
      · by_cases hr : W.1 ≤ r.submodule.dualCoannihilator
        · exact False.elim (h (hp.trans hr))
        · simp [eval, pointIndicator, hyperplaneIndicator, hp, hr]
      · by_cases hr : W.1 ≤ r.submodule.dualCoannihilator <;>
          simp [eval, pointIndicator, hyperplaneIndicator, hp, hr]
  | pointHyperplaneComplement p r h =>
      by_cases hp : memSubspace 𝔽 V p W.1
      · by_cases hr : W.1 ≤ r.submodule.dualCoannihilator
        · exact False.elim (h (hp.trans hr))
        · simp [eval, pointIndicator, hyperplaneIndicator, hp, hr]
      · by_cases hr : W.1 ≤ r.submodule.dualCoannihilator <;>
          simp [eval, pointIndicator, hyperplaneIndicator, hp, hr]

end TrivialForm

/-- A function is trivial if it is one of the eight standard forms. -/
def IsTrivial {k : ℕ} (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∃ t : TrivialForm 𝔽 V k, f = t.eval

theorem IsTrivial.isBoolean {k : ℕ} {f : Grassmannian 𝔽 V k → ℝ}
    (hf : IsTrivial 𝔽 V f) : IsBoolean 𝔽 V f := by
  obtain ⟨t, rfl⟩ := hf
  exact t.isBoolean_eval

/-- Pointwise Boolean complementation. -/
def functionComplement {k : ℕ} (f : Grassmannian 𝔽 V k → ℝ) :
    Grassmannian 𝔽 V k → ℝ :=
  fun W => 1 - f W

theorem IsBoolean.complement {k : ℕ} {f : Grassmannian 𝔽 V k → ℝ}
    (hf : IsBoolean 𝔽 V f) :
    IsBoolean 𝔽 V (functionComplement 𝔽 V f) := by
  intro W
  rcases hf W with h | h
  · exact Or.inr (by simp [functionComplement, h])
  · exact Or.inl (by simp [functionComplement, h])

theorem IsTrivial.complement {k : ℕ} {f : Grassmannian 𝔽 V k → ℝ}
    (hf : IsTrivial 𝔽 V f) :
    IsTrivial 𝔽 V (functionComplement 𝔽 V f) := by
  obtain ⟨t, rfl⟩ := hf
  refine ⟨TrivialForm.complement (𝔽 := 𝔽) (V := V) t, funext fun W => ?_⟩
  exact (TrivialForm.eval_complement (𝔽 := 𝔽) (V := V) t W).symm

/-- Degree-one triviality (DOT) of a Grassmann scheme. -/
def IsDOT [Fintype (Point 𝔽 V)] (k : ℕ) : Prop :=
  ∀ f : Grassmannian 𝔽 V k → ℝ,
    IsBoolean 𝔽 V f → HasDegreeOne 𝔽 V f → IsTrivial 𝔽 V f

namespace Restriction

variable {𝔽 V}

/-- Regard a subspace of `U` as a subspace of the ambient space. -/
def includeGrassmannian (U : Submodule 𝔽 V) {k : ℕ}
    (W : Grassmannian 𝔽 U k) : Grassmannian 𝔽 V k :=
  ⟨W.1.map U.subtype, by
    rw [Submodule.finrank_map_subtype_eq]
    exact W.2⟩

/-- Restrict a function on an ambient Grassmannian to the Grassmannian inside
`U`. -/
def restrict (U : Submodule 𝔽 V) {k : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) : Grassmannian 𝔽 U k → ℝ :=
  fun W => f (includeGrassmannian U W)

theorem includeGrassmannian_le (U : Submodule 𝔽 V) {k : ℕ}
    (W : Grassmannian 𝔽 U k) : (includeGrassmannian U W).1 ≤ U := by
  rintro _ ⟨w, _, rfl⟩
  exact w.2

theorem isBoolean_restrict (U : Submodule 𝔽 V) {k : ℕ}
    {f : Grassmannian 𝔽 V k → ℝ} (hf : IsBoolean 𝔽 V f) :
    IsBoolean 𝔽 U (restrict U f) :=
  fun W => hf (includeGrassmannian U W)

/-- An injective linear map sends projective points to projective points.  This
specialization records the point inclusion belonging to a subspace. -/
def includePoint (U : Submodule 𝔽 V) : Point 𝔽 U → Point 𝔽 V :=
  Projectivization.map U.subtype U.injective_subtype

theorem includePoint_mem (U : Submodule 𝔽 V) (p : Point 𝔽 U) :
    memSubspace 𝔽 V (includePoint U p) U := by
  induction p using Projectivization.ind with
  | h v hv =>
      rw [memSubspace, includePoint, Projectivization.map_mk,
        Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact v.2

/-- Ambient projective points which lie in `U`. -/
abbrev ContainedPoint (U : Submodule 𝔽 V) :=
  {p : Point 𝔽 V // memSubspace 𝔽 V p U}

/-- Points of a subspace are equivalent to ambient points contained in it. -/
noncomputable def pointEquivContained (U : Submodule 𝔽 V) :
    Point 𝔽 U ≃ ContainedPoint U where
  toFun p := ⟨includePoint U p, includePoint_mem U p⟩
  invFun p :=
    Projectivization.mk 𝔽
      (⟨p.1.rep, p.2 (by
        rw [Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self p.1.rep)⟩ : U)
      (by
        intro h
        apply p.1.rep_nonzero
        exact congrArg Subtype.val h)
  left_inv p := by
    apply (Projectivization.map_injective U.subtype U.injective_subtype)
    rw [Projectivization.map_mk]
    exact Projectivization.mk_rep _
  right_inv p := by
    apply Subtype.ext
    change Projectivization.mk 𝔽 p.1.rep _ = p.1
    exact Projectivization.mk_rep _

theorem memSubspace_includePoint_iff (U : Submodule 𝔽 V)
    {k : ℕ} (p : Point 𝔽 U) (W : Grassmannian 𝔽 U k) :
    memSubspace 𝔽 V (includePoint U p) (includeGrassmannian U W).1 ↔
      memSubspace 𝔽 U p W.1 := by
  induction p using Projectivization.ind with
  | h v hv =>
      simp only [memSubspace, includePoint, Projectivization.map_mk,
        Projectivization.submodule_mk, includeGrassmannian,
        Submodule.span_singleton_le_iff_mem, Submodule.mem_map]
      exact ⟨fun ⟨w, hw, heq⟩ => by
        exact (U.subtype_injective heq) ▸ hw,
        fun h => ⟨v, h, rfl⟩⟩

@[simp]
theorem pointIndicator_includePoint (U : Submodule 𝔽 V)
    {k : ℕ} (p : Point 𝔽 U) (W : Grassmannian 𝔽 U k) :
    pointIndicator 𝔽 V (includePoint U p) (includeGrassmannian U W) =
      pointIndicator 𝔽 U p W := by
  classical
  simp only [pointIndicator]
  rw [if_congr (memSubspace_includePoint_iff U p W) rfl rfl]

theorem pointIndicator_eq_zero_of_not_mem (U : Submodule 𝔽 V)
    {k : ℕ} (p : Point 𝔽 V) (hp : ¬memSubspace 𝔽 V p U)
    (W : Grassmannian 𝔽 U k) :
    pointIndicator 𝔽 V p (includeGrassmannian U W) = 0 := by
  classical
  rw [pointIndicator, if_neg]
  intro hpW
  exact hp (hpW.trans (includeGrassmannian_le U W))

/-- Restriction to a linear subspace preserves degree at most one. -/
theorem hasDegreeOne_restrict (U : Submodule 𝔽 V)
    [Fintype (Point 𝔽 V)] [Fintype (Point 𝔽 U)]
    {k : ℕ} {f : Grassmannian 𝔽 V k → ℝ}
    (hf : HasDegreeOne 𝔽 V f) :
    HasDegreeOne 𝔽 U (restrict U f) := by
  classical
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun p => c (includePoint U p), fun W => ?_⟩
  rw [restrict, hc]
  let term : Point 𝔽 V → ℝ := fun p =>
    c p * pointIndicator 𝔽 V p (includeGrassmannian U W)
  change (∑ p, term p) = _
  calc
    ∑ p, term p =
        ∑ p ∈ Finset.univ.filter (fun p => memSubspace 𝔽 V p U), term p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [term, pointIndicator_eq_zero_of_not_mem U p hp]
    _ = ∑ p : Point 𝔽 U, term (includePoint U p) := by
      symm
      refine Finset.sum_bij (fun p _ => includePoint U p) ?_ ?_ ?_ ?_
      · intro p _
        simp [includePoint_mem]
      · intro p₁ _ p₂ _ h
        exact (Projectivization.map_injective U.subtype U.injective_subtype) h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let q := (pointEquivContained U).symm ⟨p, hp⟩
        refine ⟨q, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val ((pointEquivContained U).apply_symm_apply ⟨p, hp⟩)
      · intro p _
        rfl
    _ = ∑ p : Point 𝔽 U,
        c (includePoint U p) * pointIndicator 𝔽 U p W := by
      apply Finset.sum_congr rfl
      intro p _
      simp [term, pointIndicator_includePoint]

/-- The local conclusion used at the start of the propagation argument: if the
Grassmann scheme inside `U` is DOT, then the restriction of every ambient
Boolean degree-one function to `U` is trivial. -/
theorem isTrivial_restrict_of_isDOT (U : Submodule 𝔽 V)
    [Fintype (Point 𝔽 V)] [Fintype (Point 𝔽 U)] {k : ℕ}
    (hU : GrassmannDegreeOne.IsDOT 𝔽 U k)
    {f : Grassmannian 𝔽 V k → ℝ} (hfb : IsBoolean 𝔽 V f)
    (hfd : HasDegreeOne 𝔽 V f) :
    IsTrivial 𝔽 U (restrict U f) :=
  hU _ (isBoolean_restrict U hfb) (hasDegreeOne_restrict U hfd)

end Restriction

namespace Coordinate

/-- The standard dot product on a finite coordinate space, as a bilinear form. -/
def dotForm (n : ℕ) : LinearMap.BilinForm 𝔽 (Fin n → 𝔽) :=
  dotProductBilin 𝔽 𝔽

@[simp]
theorem dotForm_apply (n : ℕ) (x y : Fin n → 𝔽) :
    dotForm 𝔽 n x y = dotProduct x y := rfl

theorem dotForm_isSymm (n : ℕ) : (dotForm 𝔽 n).IsSymm :=
  ⟨dotProduct_comm⟩

theorem dotForm_isRefl (n : ℕ) : (dotForm 𝔽 n).IsRefl :=
  (dotForm_isSymm 𝔽 n).isRefl

theorem dotForm_nondegenerate (n : ℕ) : (dotForm 𝔽 n).Nondegenerate := by
  classical
  refine (dotForm_isRefl 𝔽 n).nondegenerate_iff_separatingLeft.mpr ?_
  intro x hx
  funext i
  simpa [dotForm] using hx (Pi.single i 1)

/-- A nondegenerate bilinear form identifies projective points with projective
covectors. -/
def pointToCovector (B : LinearMap.BilinForm 𝔽 V) (hB : B.Nondegenerate) :
    Point 𝔽 V → Covector 𝔽 V :=
  Projectivization.map B (LinearMap.ker_eq_bot.mp hB.ker_eq_bot)

/-- DOT for the standard finite coordinate model used throughout the paper. -/
abbrev IsDOT (n k : ℕ) [Fintype (Point 𝔽 (Fin n → 𝔽))] : Prop :=
  GrassmannDegreeOne.IsDOT 𝔽 (Fin n → 𝔽) k

end Coordinate

end GrassmannDegreeOne
