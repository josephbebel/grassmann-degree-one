import GrassmannDegreeOne.RestrictionBoundaryCounts

/-!
# Exact boundary counts via annihilator duality

Annihilator duality turns `k`-hyperplanes in a `(k+1)`-space into projective
lines in the dual.  This file performs that reduction and isolates the final
line-incidence enumeration.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uF uV

variable (𝔽 : Type uF) [Field 𝔽] [Finite 𝔽]

namespace TrivialForm

/-- One-dimensional subspaces are the same as projective points. -/
noncomputable def linePointEquiv (L : Type*) [AddCommGroup L] [Module 𝔽 L] :
    Grassmannian 𝔽 L 1 ≃ Point 𝔽 L :=
  (Projectivization.equivSubmodule 𝔽 L).symm

omit [Finite 𝔽] in
@[simp]
theorem linePointEquiv_submodule (L : Type*) [AddCommGroup L] [Module 𝔽 L]
    (W : Grassmannian 𝔽 L 1) :
    (linePointEquiv 𝔽 L W).submodule = W.1 := by
  exact congrArg Subtype.val
    ((Projectivization.equivSubmodule 𝔽 L).apply_symm_apply W)

/-- Total number of projective lines in a space of known dimension. -/
theorem natCard_grassmannian_one
    (L : Type*) [AddCommGroup L] [Module 𝔽 L]
    [FiniteDimensional 𝔽 L] (d : ℕ)
    (hdim : Module.finrank 𝔽 L = d) :
    Nat.card (Grassmannian 𝔽 L 1) = projectivePointNumber 𝔽 d := by
  calc
    Nat.card (Grassmannian 𝔽 L 1) = Nat.card (Point 𝔽 L) :=
      Nat.card_congr (linePointEquiv 𝔽 L)
    _ = projectivePointNumber 𝔽 d := by
      rw [Projectivization.card_of_finrank 𝔽 L hdim]
      rfl

omit [Finite 𝔽] in
theorem memSubspace_line_iff_eq
    (L : Type*) [AddCommGroup L] [Module 𝔽 L]
    (p : Point 𝔽 L) (W : Grassmannian 𝔽 L 1) :
    memSubspace 𝔽 L p W.1 ↔ p = linePointEquiv 𝔽 L W := by
  let : FiniteDimensional 𝔽 W.1 :=
    FiniteDimensional.of_finrank_pos (by rw [W.2]; omega)
  constructor
  · intro hp
    apply Projectivization.submodule_injective
    rw [linePointEquiv_submodule]
    apply Submodule.eq_of_le_of_finrank_eq hp
    rw [p.finrank_submodule, W.2]
  · rintro rfl
    change (linePointEquiv 𝔽 L W).submodule ≤ W.1
    rw [linePointEquiv_submodule]

omit [Finite 𝔽] in
/-- A point coordinate on projective lines has singleton support. -/
theorem evaluationSupportCard_point_on_lines
    (L : Type*) [AddCommGroup L] [Module 𝔽 L]
    (p : Point 𝔽 L) :
    evaluationSupportCard 𝔽 L (.point p : TrivialForm 𝔽 L 1) = 1 := by
  let E :
      {W : Grassmannian 𝔽 L 1 // pointIndicator 𝔽 L p W = 1} ≃
      {q : Point 𝔽 L // q = p} := {
    toFun W := ⟨linePointEquiv 𝔽 L W.1,
      ((memSubspace_line_iff_eq 𝔽 L p W.1).1
        ((pointIndicator_eq_one_iff 𝔽 L p W.1).1 W.2)).symm⟩
    invFun q := ⟨(linePointEquiv 𝔽 L).symm q.1, by
      apply (pointIndicator_eq_one_iff 𝔽 L p _).2
      apply (memSubspace_line_iff_eq 𝔽 L p _).2
      simpa using q.2.symm⟩
    left_inv W := by
      apply Subtype.ext
      exact (linePointEquiv 𝔽 L).symm_apply_apply W.1
    right_inv q := by
      apply Subtype.ext
      exact (linePointEquiv 𝔽 L).apply_symm_apply q.1
  }
  calc
    evaluationSupportCard 𝔽 L (.point p : TrivialForm 𝔽 L 1) =
        Nat.card {W : Grassmannian 𝔽 L 1 //
          pointIndicator 𝔽 L p W = 1} := rfl
    _ = Nat.card {q : Point 𝔽 L // q = p} := Nat.card_congr E
    _ = 1 := by simp

/-- A hyperplane coordinate on projective lines is supported on the
projectivization of its kernel. -/
theorem evaluationSupportCard_hyperplane_on_lines
    (L : Type*) [AddCommGroup L] [Module 𝔽 L] [FiniteDimensional 𝔽 L]
    (k : ℕ) (hdim : Module.finrank 𝔽 L = k + 1)
    (r : Covector 𝔽 L) :
    evaluationSupportCard 𝔽 L (.hyperplane r : TrivialForm 𝔽 L 1) =
      projectivePointNumber 𝔽 k := by
  let H := r.submodule.dualCoannihilator
  have hHdim : Module.finrank 𝔽 H = k := by
    have hker := finrank_covectorKernel_add_one 𝔽 L r
    dsimp [H]
    omega
  let E :
      {W : Grassmannian 𝔽 L 1 // hyperplaneIndicator 𝔽 L r W = 1} ≃
      Restriction.ContainedPoint H := {
    toFun W := ⟨linePointEquiv 𝔽 L W.1, by
      rw [memSubspace, linePointEquiv_submodule]
      exact (hyperplaneIndicator_eq_one_iff 𝔽 L r W.1).1 W.2⟩
    invFun p := ⟨(linePointEquiv 𝔽 L).symm p.1, by
      apply (hyperplaneIndicator_eq_one_iff 𝔽 L r _).2
      rw [← linePointEquiv_submodule 𝔽 L
        ((linePointEquiv 𝔽 L).symm p.1)]
      simpa [memSubspace, H] using p.2⟩
    left_inv W := by
      apply Subtype.ext
      exact (linePointEquiv 𝔽 L).symm_apply_apply W.1
    right_inv p := by
      apply Subtype.ext
      exact (linePointEquiv 𝔽 L).apply_symm_apply p.1
  }
  calc
    evaluationSupportCard 𝔽 L (.hyperplane r : TrivialForm 𝔽 L 1) =
        Nat.card {W : Grassmannian 𝔽 L 1 //
          hyperplaneIndicator 𝔽 L r W = 1} := rfl
    _ = Nat.card (Restriction.ContainedPoint H) := Nat.card_congr E
    _ = Nat.card (Point 𝔽 H) :=
      Nat.card_congr (Restriction.pointEquivContained H).symm
    _ = projectivePointNumber 𝔽 k := by
      rw [Projectivization.card_of_finrank 𝔽 H hHdim]
      rfl

omit [Finite 𝔽] in
/-- Support cardinality is preserved by annihilator duality together with the
explicit constructor swap. -/
theorem evaluationSupportCard_dual
    (M : Type*) [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M]
    (n k : ℕ) (hn : Module.finrank 𝔽 M = n) (hk : k ≤ n)
    (t : TrivialForm 𝔽 M k) :
    evaluationSupportCard 𝔽 M t =
      evaluationSupportCard 𝔽 (Module.Dual 𝔽 M)
        (dualTrivialForm 𝔽 M (doubleDualGeometryLaw 𝔽 M) t :
          TrivialForm 𝔽 (Module.Dual 𝔽 M) (n - k)) := by
  let e := annihilatorGrassmannianEquiv 𝔽 M n k hn hk
  let td : TrivialForm 𝔽 (Module.Dual 𝔽 M) (n - k) :=
    dualTrivialForm 𝔽 M (doubleDualGeometryLaw 𝔽 M) t
  have heval := dualTrivialForm_eval 𝔽 M (doubleDualGeometryLaw 𝔽 M)
    n k hn hk t
  let E :
      {W : Grassmannian 𝔽 M k //
        eval (𝔽 := 𝔽) (V := M) t W = 1} ≃
      {W : Grassmannian 𝔽 (Module.Dual 𝔽 M) (n - k) //
        eval (𝔽 := 𝔽) (V := Module.Dual 𝔽 M) td W = 1} := {
    toFun W := ⟨e W.1, by
      have h := congrFun heval (e W.1)
      have ht : eval (𝔽 := 𝔽) (V := M) t W.1 =
          eval (𝔽 := 𝔽) (V := Module.Dual 𝔽 M) td (e W.1) := by
        simpa [transportGrassmannFunction, e, td] using h
      exact ht.symm.trans W.2⟩
    invFun W := ⟨e.symm W.1, by
      have h := congrFun heval W.1
      have ht : eval (𝔽 := 𝔽) (V := M) t (e.symm W.1) =
          eval (𝔽 := 𝔽) (V := Module.Dual 𝔽 M) td W.1 := by
        simpa [transportGrassmannFunction, e, td] using h
      exact ht.trans W.2⟩
    left_inv W := by
      apply Subtype.ext
      exact e.symm_apply_apply W.1
    right_inv W := by
      apply Subtype.ext
      exact e.apply_symm_apply W.1
  }
  exact Nat.card_congr E

/-- Expected support sizes for forms on projective lines of a
`(k+1)`-dimensional space. -/
noncomputable def expectedLineSupportCard (k : ℕ) {L : Type*}
    [AddCommGroup L] [Module 𝔽 L] : TrivialForm 𝔽 L 1 → ℕ
  | .zero => 0
  | .one => projectivePointNumber 𝔽 (k + 1)
  | .point _ => 1
  | .pointComplement _ => projectivePointNumber 𝔽 (k + 1) - 1
  | .hyperplane _ => projectivePointNumber 𝔽 k
  | .hyperplaneComplement _ => Nat.card 𝔽 ^ k
  | .pointHyperplane _ _ _ => projectivePointNumber 𝔽 k + 1
  | .pointHyperplaneComplement _ _ _ => Nat.card 𝔽 ^ k - 1

/-- Final line-incidence enumeration.  Its primitive content is that a point
coordinate has singleton support and a hyperplane coordinate has `[k]_q`
points of support; the other six rows are unions and complements. -/
def CodimensionOneLineExactSupportCounts (_universeWitness : Type uV)
    (k : ℕ) : Prop :=
  ∀ (L : Type uV) [AddCommGroup L] [Module 𝔽 L] [FiniteDimensional 𝔽 L],
    Module.finrank 𝔽 L = k + 1 →
      ∀ t : TrivialForm 𝔽 L 1,
        evaluationSupportCard 𝔽 L t = expectedLineSupportCard 𝔽 k t

/-- The two elementary finite-set identities left after the primitive point
and hyperplane counts: complementation takes the support complement, and the
two nonincident summands in a mixed form have disjoint support. -/
def LineSupportBooleanAlgebra (_universeWitness : Type uV) : Prop :=
  ∀ (L : Type uV) [AddCommGroup L] [Module 𝔽 L] [FiniteDimensional 𝔽 L],
    (∀ t : TrivialForm 𝔽 L 1,
      evaluationSupportCard 𝔽 L (t.complement) =
        Nat.card (Grassmannian 𝔽 L 1) - evaluationSupportCard 𝔽 L t) ∧
    ∀ (p : Point 𝔽 L) (r : Covector 𝔽 L) (h : ¬Incident 𝔽 L p r),
      evaluationSupportCard 𝔽 L
          (.pointHyperplane p r h : TrivialForm 𝔽 L 1) =
        evaluationSupportCard 𝔽 L (.point p : TrivialForm 𝔽 L 1) +
          evaluationSupportCard 𝔽 L (.hyperplane r : TrivialForm 𝔽 L 1)

/-- The Boolean support identities hold over every finite field. -/
theorem lineSupportBooleanAlgebra (universeWitness : Type uV) :
    LineSupportBooleanAlgebra 𝔽 universeWitness := by
  unfold LineSupportBooleanAlgebra
  intro L _ _ _
  let : Finite L := Module.finite_of_finite 𝔽
  let : Finite (Submodule 𝔽 L) :=
    Finite.of_injective (fun S : Submodule 𝔽 L ↦ (S : Set L))
      SetLike.coe_injective
  let : Finite (Grassmannian 𝔽 L 1) :=
    Finite.of_injective (fun W : Grassmannian 𝔽 L 1 ↦ W.1)
      Subtype.val_injective
  let : Fintype (Grassmannian 𝔽 L 1) := Fintype.ofFinite _
  constructor
  · intro t
    let P : Grassmannian 𝔽 L 1 → Prop := fun W =>
      eval (𝔽 := 𝔽) (V := L) t W = 1
    let E :
        {W : Grassmannian 𝔽 L 1 //
          eval (𝔽 := 𝔽) (V := L) t.complement W = 1} ≃
        {W : Grassmannian 𝔽 L 1 // ¬P W} := {
      toFun W := ⟨W.1, by
        intro hP
        have hw := W.2
        rw [eval_complement, hP] at hw
        norm_num at hw⟩
      invFun W := ⟨W.1, by
        rcases isBoolean_eval (𝔽 := 𝔽) (V := L) t W.1 with hzero | hone
        · simp [eval_complement, hzero]
        · exact False.elim (W.2 hone)⟩
      left_inv W := by cases W; rfl
      right_inv W := by cases W; rfl
    }
    calc
      evaluationSupportCard 𝔽 L t.complement = Nat.card {W // ¬P W} :=
        Nat.card_congr E
      _ = Nat.card (Grassmannian 𝔽 L 1) - Nat.card {W // P W} := by
        simp only [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_compl P
      _ = Nat.card (Grassmannian 𝔽 L 1) -
          evaluationSupportCard 𝔽 L t := rfl
  · intro p r hpr
    let P : Grassmannian 𝔽 L 1 → Prop := fun W =>
      pointIndicator 𝔽 L p W = 1
    let H : Grassmannian 𝔽 L 1 → Prop := fun W =>
      hyperplaneIndicator 𝔽 L r W = 1
    have hdisj : Disjoint P H := by
      rw [disjoint_iff]
      funext W
      apply propext
      constructor
      · rintro ⟨hp, hr⟩
        exact hpr (((pointIndicator_eq_one_iff 𝔽 L p W).1 hp).trans
          ((hyperplaneIndicator_eq_one_iff 𝔽 L r W).1 hr))
      · exact False.elim
    let E :
        {W : Grassmannian 𝔽 L 1 //
          eval (𝔽 := 𝔽) (V := L) (.pointHyperplane p r hpr) W = 1} ≃
        {W : Grassmannian 𝔽 L 1 // P W ∨ H W} := {
      toFun W := ⟨W.1, by
        by_cases hp : memSubspace 𝔽 L p W.1.1
        · exact Or.inl ((pointIndicator_eq_one_iff 𝔽 L p W.1).2 hp)
        · have hsum := W.2
          change pointIndicator 𝔽 L p W.1 +
            hyperplaneIndicator 𝔽 L r W.1 = 1 at hsum
          have hp0 : pointIndicator 𝔽 L p W.1 = 0 := by
            simp [pointIndicator, hp]
          rw [hp0, zero_add] at hsum
          exact Or.inr hsum⟩
      invFun W := ⟨W.1, by
        rcases W.2 with hp | hr
        · have hp' := (pointIndicator_eq_one_iff 𝔽 L p W.1).1 hp
          have hr' : ¬W.1.1 ≤ r.submodule.dualCoannihilator :=
            fun h => hpr (hp'.trans h)
          change pointIndicator 𝔽 L p W.1 +
            hyperplaneIndicator 𝔽 L r W.1 = 1
          rw [hp]
          simp [hyperplaneIndicator, hr']
        · have hr' := (hyperplaneIndicator_eq_one_iff 𝔽 L r W.1).1 hr
          have hp' : ¬memSubspace 𝔽 L p W.1.1 :=
            fun h => hpr (h.trans hr')
          change pointIndicator 𝔽 L p W.1 +
            hyperplaneIndicator 𝔽 L r W.1 = 1
          rw [hr]
          simp [pointIndicator, hp']⟩
      left_inv W := by cases W; rfl
      right_inv W := by cases W; rfl
    }
    calc
      evaluationSupportCard 𝔽 L (.pointHyperplane p r hpr) =
          Nat.card {W // P W ∨ H W} := Nat.card_congr E
      _ = Nat.card {W // P W} + Nat.card {W // H W} := by
        simp only [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_or_disjoint P H hdisj
      _ = evaluationSupportCard 𝔽 L (.point p) +
          evaluationSupportCard 𝔽 L (.hyperplane r) := rfl

/-- Primitive projective counts plus the two Boolean support identities give
the full eight-constructor line enumeration. -/
theorem codimensionOneLineExactSupportCounts_of_booleanAlgebra
    (universeWitness : Type uV) {k : ℕ}
    (hbool : LineSupportBooleanAlgebra 𝔽 universeWitness) :
    CodimensionOneLineExactSupportCounts 𝔽 universeWitness k := by
  intro L _ _ _ hdim t
  unfold LineSupportBooleanAlgebra at hbool
  obtain ⟨hcompl, hmixed⟩ := hbool L
  have htotal : Nat.card (Grassmannian 𝔽 L 1) =
      projectivePointNumber 𝔽 (k + 1) :=
    natCard_grassmannian_one 𝔽 L (k + 1) hdim
  have hsucc := projectivePointNumber_succ 𝔽 k
  cases t with
  | zero => simp [expectedLineSupportCard]
  | one => simp [expectedLineSupportCard, htotal]
  | point p =>
      simpa [expectedLineSupportCard] using
        evaluationSupportCard_point_on_lines 𝔽 L p
  | pointComplement p =>
      simpa [expectedLineSupportCard, TrivialForm.complement, htotal,
        evaluationSupportCard_point_on_lines] using
        hcompl (.point p)
  | hyperplane r =>
      simpa [expectedLineSupportCard] using
        evaluationSupportCard_hyperplane_on_lines 𝔽 L k hdim r
  | hyperplaneComplement r =>
      have h := hcompl (.hyperplane r)
      rw [evaluationSupportCard_hyperplane_on_lines 𝔽 L k hdim r,
        htotal] at h
      simpa [expectedLineSupportCard, TrivialForm.complement] using
        h.trans (by omega)
  | pointHyperplane p r hpr =>
      simpa [expectedLineSupportCard,
        Nat.add_comm,
        evaluationSupportCard_point_on_lines,
        evaluationSupportCard_hyperplane_on_lines 𝔽 L k hdim] using
          hmixed p r hpr
  | pointHyperplaneComplement p r hpr =>
      have hm := hmixed p r hpr
      rw [evaluationSupportCard_point_on_lines 𝔽 L p,
        evaluationSupportCard_hyperplane_on_lines 𝔽 L k hdim r] at hm
      have hc := hcompl (.pointHyperplane p r hpr)
      rw [hm, htotal] at hc
      simpa [expectedLineSupportCard, TrivialForm.complement] using
        hc.trans (by omega)

omit [Finite 𝔽] in
/-- The line enumeration implies all eight exact support counts for
`k`-hyperplanes. -/
theorem codimensionOneExactSupportCounts_of_lineCounts
    (universeWitness : Type uV) {k : ℕ}
    (hlines : CodimensionOneLineExactSupportCounts 𝔽
      (ULift.{max uF uV} Unit) k) :
    CodimensionOneExactSupportCounts 𝔽 universeWitness k := by
  intro M _ _ _ hdim t
  have hdualDim : Module.finrank 𝔽 (Module.Dual 𝔽 M) = k + 1 := by
    rw [Subspace.dual_finrank_eq, hdim]
  have hsub : (k + 1) - k = 1 := by omega
  let td : TrivialForm 𝔽 (Module.Dual 𝔽 M) 1 :=
    dualTrivialForm 𝔽 M (doubleDualGeometryLaw 𝔽 M) t
  have hd := evaluationSupportCard_dual 𝔽 M (k + 1) k hdim (by omega) t
  rw [hsub] at hd
  calc
    evaluationSupportCard 𝔽 M t =
        evaluationSupportCard 𝔽 (Module.Dual 𝔽 M) td := by
      simpa [td] using hd
    _ = expectedLineSupportCard 𝔽 k td := hlines _ hdualDim td
    _ = expectedCodimensionOneSupportCard 𝔽 M t := by
      cases t <;>
        simp [td, dualTrivialForm, expectedLineSupportCard,
          expectedCodimensionOneSupportCard]

/-- Full exact support enumeration at the codimension-one boundary. -/
theorem codimensionOneExactSupportCounts
    (universeWitness : Type uV) {k : ℕ} :
    CodimensionOneExactSupportCounts 𝔽 universeWitness k :=
  codimensionOneExactSupportCounts_of_lineCounts 𝔽 universeWitness
    (codimensionOneLineExactSupportCounts_of_booleanAlgebra 𝔽
      (ULift.{max uF uV} Unit)
      (lineSupportBooleanAlgebra 𝔽 (ULift.{max uF uV} Unit)))

/-- Hence finite fields satisfy the support-cardinality separation statement
for every `k ≥ 2`. -/
theorem codimensionOneSupportCardinalitySeparated
    (universeWitness : Type uV) [AddCommGroup universeWitness]
    [Module 𝔽 universeWitness] {k : ℕ} (h2k : 2 ≤ k) :
    CodimensionOneSupportCardinalitySeparated 𝔽 universeWitness k :=
  codimensionOneSupportCardinalitySeparated_of_exactCounts_of_two_le
    𝔽 universeWitness h2k
      (codimensionOneExactSupportCounts 𝔽 universeWitness)

/-- In particular, polarity is unique for `k`-hyperplanes in every
`(k+1)`-dimensional vector space over a finite field. -/
theorem codimensionOnePolarityUnique
    (universeWitness : Type uV) [AddCommGroup universeWitness]
    [Module 𝔽 universeWitness] {k : ℕ} (h2k : 2 ≤ k) :
    CodimensionOnePolarityUnique 𝔽 universeWitness k :=
  codimensionOnePolarityUnique_of_exactSupportCounts_of_two_le
    𝔽 universeWitness h2k
      (codimensionOneExactSupportCounts 𝔽 universeWitness)

end TrivialForm

end GrassmannDegreeOne
