import GrassmannDegreeOne.RestrictionTables

/-!
# Uniqueness of the polarity of a trivial form

This file separates the formal uniqueness argument from the finite-dimensional
extension geometry on which it depends.  The intended geometric theorem says
that, when `2 ≤ k` and `k + 2 ≤ finrank 𝔽 V`, trivial forms of opposite
polarity can be separated by a `k`-subspace.  The incidence realizations used
by that argument and the finite matrix of pairs of trivial forms are proved
below.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace TrivialForm

/-- Two presentations have the same value on every `k`-subspace. -/
def EvaluationsEqual {k : ℕ} (t s : TrivialForm 𝔽 V k) : Prop :=
  ∀ W : Grassmannian 𝔽 V k,
    eval (𝔽 := 𝔽) (V := V) t W = eval (𝔽 := 𝔽) (V := V) s W

/-- The desired classification uniqueness statement: the function represented
by a trivial form determines whether that form is positive or negative. -/
def PolarityUnique (k : ℕ) : Prop :=
  ∀ t s : TrivialForm 𝔽 V k,
    EvaluationsEqual 𝔽 V t s → polarity 𝔽 V t = polarity 𝔽 V s

/-- The geometric separation statement needed for polarity uniqueness. -/
def OppositePolaritySeparated (k : ℕ) : Prop :=
  ∀ t s : TrivialForm 𝔽 V k,
    polarity 𝔽 V t ≠ polarity 𝔽 V s →
      ∃ W : Grassmannian 𝔽 V k,
        eval (𝔽 := 𝔽) (V := V) t W ≠ eval (𝔽 := 𝔽) (V := V) s W

/-- Package the numerical range together with geometric separation. -/
structure GeometricSeparationHypothesis [FiniteDimensional 𝔽 V]
    (k : ℕ) : Prop where
  two_le : 2 ≤ k
  add_two_le_finrank : k + 2 ≤ Module.finrank 𝔽 V
  separates : OppositePolaritySeparated 𝔽 V k

theorem polarityUnique_of_oppositePolaritySeparated {k : ℕ}
    (hsep : OppositePolaritySeparated 𝔽 V k) : PolarityUnique 𝔽 V k := by
  intro t s heval
  by_contra hpol
  obtain ⟨W, hW⟩ := hsep t s hpol
  exact hW (heval W)

theorem GeometricSeparationHypothesis.polarityUnique
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (h : GeometricSeparationHypothesis 𝔽 V k) : PolarityUnique 𝔽 V k :=
  polarityUnique_of_oppositePolaritySeparated 𝔽 V h.separates

/-! ## Elementary indicator separation lemmas

These lemmas are the terminal steps of the geometric argument: once a
`k`-subspace with the stated incidences has been extended, its indicator
values separate the corresponding coordinates.
-/

@[simp]
theorem pointIndicator_eq_one_iff {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    pointIndicator 𝔽 V p W = 1 ↔ memSubspace 𝔽 V p W.1 := by
  classical
  simp [pointIndicator]

@[simp]
theorem pointIndicator_eq_zero_iff {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    pointIndicator 𝔽 V p W = 0 ↔ ¬memSubspace 𝔽 V p W.1 := by
  classical
  simp [pointIndicator]

@[simp]
theorem hyperplaneIndicator_eq_one_iff {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    hyperplaneIndicator 𝔽 V r W = 1 ↔
      W.1 ≤ r.submodule.dualCoannihilator := by
  classical
  simp [hyperplaneIndicator]

@[simp]
theorem hyperplaneIndicator_eq_zero_iff {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) :
    hyperplaneIndicator 𝔽 V r W = 0 ↔
      ¬W.1 ≤ r.submodule.dualCoannihilator := by
  classical
  simp [hyperplaneIndicator]

/-- A subspace containing `p` but not contained in `ker r` separates the two
basic indicators. -/
theorem pointIndicator_ne_hyperplaneIndicator_of_mem_of_not_le {k : ℕ}
    (p : Point 𝔽 V) (r : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hp : memSubspace 𝔽 V p W.1)
    (hr : ¬W.1 ≤ r.submodule.dualCoannihilator) :
    pointIndicator 𝔽 V p W ≠ hyperplaneIndicator 𝔽 V r W := by
  simp [pointIndicator, hyperplaneIndicator, hp, hr]

/-- A subspace omitting `p` and contained in `ker r` separates the same two
indicators in the other direction. -/
theorem pointIndicator_ne_hyperplaneIndicator_of_not_mem_of_le {k : ℕ}
    (p : Point 𝔽 V) (r : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hp : ¬memSubspace 𝔽 V p W.1)
    (hr : W.1 ≤ r.submodule.dualCoannihilator) :
    pointIndicator 𝔽 V p W ≠ hyperplaneIndicator 𝔽 V r W := by
  simp [pointIndicator, hyperplaneIndicator, hp, hr]

/-- Point and complemented-point presentations are separated whenever the
two indicated points have the same incidence with a test subspace. -/
theorem pointIndicator_ne_pointComplement_of_same_incidence {k : ℕ}
    (p q : Point 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hinc : memSubspace 𝔽 V p W.1 ↔ memSubspace 𝔽 V q W.1) :
    pointIndicator 𝔽 V p W ≠ 1 - pointIndicator 𝔽 V q W := by
  classical
  by_cases hp : memSubspace 𝔽 V p W.1
  · have hq := hinc.mp hp
    simp [pointIndicator, hp, hq]
  · have hq : ¬memSubspace 𝔽 V q W.1 := fun h => hp (hinc.mpr h)
    simp [pointIndicator, hp, hq]

/-- Hyperplane and complemented-hyperplane presentations are separated when
the two kernels have the same containment status on a test subspace. -/
theorem hyperplaneIndicator_ne_hyperplaneComplement_of_same_incidence
    {k : ℕ} (r s : Covector 𝔽 V) (W : Grassmannian 𝔽 V k)
    (hinc : (W.1 ≤ r.submodule.dualCoannihilator) ↔
      W.1 ≤ s.submodule.dualCoannihilator) :
    hyperplaneIndicator 𝔽 V r W ≠ 1 - hyperplaneIndicator 𝔽 V s W := by
  classical
  by_cases hr : W.1 ≤ r.submodule.dualCoannihilator
  · have hs := hinc.mp hr
    simp [hyperplaneIndicator, hr, hs]
  · have hs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
      fun h => hr (hinc.mpr h)
    simp [hyperplaneIndicator, hr, hs]

/-! ## Finite-dimensional incidence realizations

The following constructions discharge the basic extension geometry used by
the separation matrix.  In particular, a complement transverse to both a
point and a hyperplane realizes the final simultaneous incidence pattern.
-/

/-- A projective covector has a codimension-one kernel. -/
theorem finrank_covectorKernel_add_one [FiniteDimensional 𝔽 V]
    (r : Covector 𝔽 V) :
    Module.finrank 𝔽 r.submodule.dualCoannihilator + 1 =
      Module.finrank 𝔽 V := by
  have hdim :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq r.submodule
  rw [r.finrank_submodule] at hdim
  omega

/-- Every point extends to a `k`-subspace once `1 ≤ k ≤ finrank V`. -/
theorem exists_grassmannian_containing_point [FiniteDimensional 𝔽 V]
    {k : ℕ} (p : Point 𝔽 V) (h1k : 1 ≤ k)
    (hkV : k ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k, memSubspace 𝔽 V p W.1 := by
  have hpdim : Module.finrank 𝔽 p.submodule ≤ k := by
    rw [p.finrank_submodule]
    exact h1k
  obtain ⟨W, hpW, hW⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 V
      p.submodule k hpdim hkV
  exact ⟨⟨W, hW⟩, hpW⟩

/-- If there is at least one spare dimension, a `k`-subspace can omit a
prescribed point. -/
theorem exists_grassmannian_omitting_point [FiniteDimensional 𝔽 V]
    {k : ℕ} (p : Point 𝔽 V)
    (hkV : k + 1 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k, ¬memSubspace 𝔽 V p W.1 := by
  obtain ⟨Q, hQ⟩ := p.submodule.exists_isCompl
  have hQdim : k ≤ Module.finrank 𝔽 Q := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hQ
    rw [p.finrank_submodule] at hdim
    omega
  obtain ⟨D, hD⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽 Q k hQdim
  let W : Submodule 𝔽 V := D.map Q.subtype
  have hWdim : Module.finrank 𝔽 W = k := by
    exact (Submodule.finrank_map_subtype_eq Q D).trans hD
  refine ⟨⟨W, hWdim⟩, ?_⟩
  intro hpW
  have hWQ : W ≤ Q := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hpbot : p.submodule ≤ ⊥ := fun x hx ↦
    hQ.disjoint.le_bot ⟨hx, hWQ (hpW hx)⟩
  have hdimle := Submodule.finrank_mono hpbot
  rw [p.finrank_submodule, finrank_bot] at hdimle
  omega

/-- A projective hyperplane contains a `k`-subspace whenever `k` is at most
`finrank V - 1`. -/
theorem exists_grassmannian_le_covectorKernel [FiniteDimensional 𝔽 V]
    {k : ℕ} (r : Covector 𝔽 V)
    (hkV : k + 1 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      W.1 ≤ r.submodule.dualCoannihilator := by
  let H := r.submodule.dualCoannihilator
  have hkH : k ≤ Module.finrank 𝔽 H := by
    have hdim := finrank_covectorKernel_add_one 𝔽 V r
    dsimp [H]
    omega
  obtain ⟨D, hD⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽 H k hkH
  let W := Restriction.includeGrassmannian H (⟨D, hD⟩ : Grassmannian 𝔽 H k)
  refine ⟨W, ?_⟩
  exact Restriction.includeGrassmannian_le H ⟨D, hD⟩

/-- A positive-dimensional `k`-subspace can be chosen not to lie in a fixed
projective hyperplane. -/
theorem exists_grassmannian_not_le_covectorKernel [FiniteDimensional 𝔽 V]
    {k : ℕ} (r : Covector 𝔽 V) (h1k : 1 ≤ k)
    (hkV : k ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      ¬W.1 ≤ r.submodule.dualCoannihilator := by
  let H := r.submodule.dualCoannihilator
  have hHlt : Module.finrank 𝔽 H < Module.finrank 𝔽 V := by
    have hdim := finrank_covectorKernel_add_one 𝔽 V r
    dsimp [H]
    omega
  obtain ⟨x, hx⟩ := H.exists_of_finrank_lt hHlt
  have hxH : x ∉ H := by
    simpa using hx 1 one_ne_zero
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply hxH
    simp [hxzero]
  have hxdim : Module.finrank 𝔽 (𝔽 ∙ x) ≤ k := by
    rw [finrank_span_singleton hx0]
    exact h1k
  obtain ⟨W, hxW, hW⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 V
      (𝔽 ∙ x) k hxdim hkV
  refine ⟨⟨W, hW⟩, ?_⟩
  intro hWH
  exact hxH (hWH (hxW (Submodule.mem_span_singleton_self x)))

/-- If `p` is incident with `r`, they can simultaneously realize indicator
pattern `(1,1)`. -/
theorem exists_grassmannian_point_mem_le_covectorKernel
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hpr : Incident 𝔽 V p r) (h1k : 1 ≤ k)
    (hkV : k + 1 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      memSubspace 𝔽 V p W.1 ∧ W.1 ≤ r.submodule.dualCoannihilator := by
  let H := r.submodule.dualCoannihilator
  let q := RestrictionTable.containedPoint 𝔽 V H p hpr
  have hkH : k ≤ Module.finrank 𝔽 H := by
    have hdim := finrank_covectorKernel_add_one 𝔽 V r
    dsimp [H]
    omega
  obtain ⟨D, hqD⟩ :=
    exists_grassmannian_containing_point 𝔽 H q h1k hkH
  let W := Restriction.includeGrassmannian H D
  refine ⟨W, ?_, Restriction.includeGrassmannian_le H D⟩
  rw [← RestrictionTable.include_containedPoint 𝔽 V H p hpr]
  exact (Restriction.memSubspace_includePoint_iff H q D).2 hqD

/-- A `k`-subspace can contain `p` and escape `ker r`; when `p` itself lies
in the kernel, the assumption `2 ≤ k` supplies room for one escaping vector. -/
theorem exists_grassmannian_point_mem_not_le_covectorKernel
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (h2k : 2 ≤ k) (hkV : k ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      memSubspace 𝔽 V p W.1 ∧ ¬W.1 ≤ r.submodule.dualCoannihilator := by
  let H := r.submodule.dualCoannihilator
  have hHlt : Module.finrank 𝔽 H < Module.finrank 𝔽 V := by
    have hdim := finrank_covectorKernel_add_one 𝔽 V r
    dsimp [H]
    omega
  obtain ⟨x, hx⟩ := H.exists_of_finrank_lt hHlt
  have hxH : x ∉ H := by
    simpa using hx 1 one_ne_zero
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply hxH
    simp [hxzero]
  let N := p.submodule ⊔ (𝔽 ∙ x)
  have hNdim : Module.finrank 𝔽 N ≤ k := by
    calc
      Module.finrank 𝔽 N ≤
          Module.finrank 𝔽 p.submodule + Module.finrank 𝔽 (𝔽 ∙ x) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = 2 := by rw [p.finrank_submodule, finrank_span_singleton hx0]
      _ ≤ k := h2k
  obtain ⟨W, hNW, hW⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 V N k hNdim hkV
  refine ⟨⟨W, hW⟩, (show p.submodule ≤ N from le_sup_left).trans hNW, ?_⟩
  intro hWH
  apply hxH
  apply hWH
  apply hNW
  exact (show 𝔽 ∙ x ≤ N from le_sup_right) (Submodule.mem_span_singleton_self x)

/-- With two spare ambient dimensions one can omit `p` while remaining inside
`ker r`, realizing indicator pattern `(0,1)`. -/
theorem exists_grassmannian_point_not_mem_le_covectorKernel
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      ¬memSubspace 𝔽 V p W.1 ∧ W.1 ≤ r.submodule.dualCoannihilator := by
  by_cases hpr : Incident 𝔽 V p r
  · let H := r.submodule.dualCoannihilator
    let q := RestrictionTable.containedPoint 𝔽 V H p hpr
    have hkH : k + 1 ≤ Module.finrank 𝔽 H := by
      have hdim := finrank_covectorKernel_add_one 𝔽 V r
      dsimp [H]
      omega
    obtain ⟨D, hqD⟩ :=
      exists_grassmannian_omitting_point 𝔽 H (k := k) q hkH
    let W := Restriction.includeGrassmannian H D
    refine ⟨W, ?_, Restriction.includeGrassmannian_le H D⟩
    intro hpW
    have hqW : memSubspace 𝔽 H q D.1 :=
      (Restriction.memSubspace_includePoint_iff H q D).1 ?_
    · exact hqD hqW
    · rw [RestrictionTable.include_containedPoint 𝔽 V H p hpr]
      exact hpW
  · obtain ⟨W, hWH⟩ :=
      exists_grassmannian_le_covectorKernel 𝔽 V (k := k) r (by omega)
    refine ⟨W, ?_, hWH⟩
    exact fun hpW => hpr (hpW.trans hWH)

/-- A `k`-subspace can simultaneously omit a prescribed projective point and
escape a prescribed projective hyperplane.

The assumptions here are sharp at the level of dimensions: positive
dimension is needed to escape the hyperplane, and one spare ambient dimension
is needed to omit the point.  The stronger bounds `2 ≤ k` and
`k + 2 ≤ finrank V` used by the separation theorem imply these. -/
theorem exists_grassmannian_point_not_mem_not_le_covectorKernel
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (h1k : 1 ≤ k) (hkV : k + 1 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      ¬memSubspace 𝔽 V p W.1 ∧
        ¬W.1 ≤ r.submodule.dualCoannihilator := by
  let P := p.submodule
  let H := r.submodule.dualCoannihilator
  have hHlt : Module.finrank 𝔽 H < Module.finrank 𝔽 V := by
    have hdim := finrank_covectorKernel_add_one 𝔽 V r
    dsimp [H]
    omega
  have hPlt : Module.finrank 𝔽 P < Module.finrank 𝔽 V := by
    have hpdim : Module.finrank 𝔽 P = 1 := by
      dsimp [P]
      exact p.finrank_submodule
    omega
  obtain ⟨a, ha⟩ := H.exists_of_finrank_lt hHlt
  have haH : a ∉ H := by
    simpa using ha 1 one_ne_zero
  obtain ⟨b, hb⟩ := P.exists_of_finrank_lt hPlt
  have hbP : b ∉ P := by
    simpa using hb 1 one_ne_zero
  obtain ⟨x, hxH, hxP⟩ : ∃ x : V, x ∉ H ∧ x ∉ P := by
    by_cases haP : a ∈ P
    · by_cases hbH : b ∈ H
      · refine ⟨a + b, ?_, ?_⟩
        · intro habH
          apply haH
          have := H.sub_mem habH hbH
          simpa using this
        · intro habP
          apply hbP
          have := P.sub_mem habP haP
          simpa [add_comm] using this
      · exact ⟨b, hbH, hbP⟩
    · exact ⟨a, haH, haP⟩
  have hx0 : x ≠ 0 := by
    intro hx
    apply hxH
    simp [hx]
  let X : Submodule 𝔽 V := 𝔽 ∙ x
  have hPX : Disjoint P X := by
    dsimp [X]
    exact Submodule.disjoint_span_singleton_of_notMem hxP
  obtain ⟨C, hC⟩ := (P ⊔ X).exists_isCompl
  let Q : Submodule 𝔽 V := X ⊔ C
  have hPQ : IsCompl P Q := by
    dsimp [Q]
    exact hPX.isCompl_sup_right_of_isCompl_sup_left hC
  have hXQ : X ≤ Q := by
    exact le_sup_left
  have hkQ : k ≤ Module.finrank 𝔽 Q := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hPQ
    have hpdim : Module.finrank 𝔽 P = 1 := by
      dsimp [P]
      exact p.finrank_submodule
    omega
  let XQ : Submodule 𝔽 Q := X.comap Q.subtype
  have hXQdim : Module.finrank 𝔽 XQ = 1 := by
    exact (Submodule.comapSubtypeEquivOfLe hXQ).finrank_eq.trans
      (finrank_span_singleton hx0)
  obtain ⟨D, hXQD, hDdim⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 Q
      XQ k (by omega) hkQ
  let W : Submodule 𝔽 V := D.map Q.subtype
  have hWdim : Module.finrank 𝔽 W = k :=
    (Submodule.finrank_map_subtype_eq Q D).trans hDdim
  have hWQ : W ≤ Q := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hxW : x ∈ W := by
    let xQ : Q := ⟨x, hXQ (Submodule.mem_span_singleton_self x)⟩
    have hxXQ : xQ ∈ XQ := by
      change x ∈ X
      exact Submodule.mem_span_singleton_self x
    exact ⟨xQ, hXQD hxXQ, rfl⟩
  refine ⟨⟨W, hWdim⟩, ?_, ?_⟩
  · intro hpW
    have hpbot : P ≤ ⊥ := fun y hy ↦
      hPQ.disjoint.le_bot ⟨hy, hWQ (hpW hy)⟩
    have hdimle := Submodule.finrank_mono hpbot
    have hpdim : Module.finrank 𝔽 P = 1 := by
      dsimp [P]
      exact p.finrank_submodule
    rw [hpdim, finrank_bot] at hdimle
    omega
  · intro hWH
    exact hxH (hWH hxW)

/-- The simultaneous omission/escape pattern in the numerical range used by
`GeometricSeparationHypothesis`. -/
theorem exists_grassmannian_point_not_mem_not_le_covectorKernel_of_targetRange
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      ¬memSubspace 𝔽 V p W.1 ∧
        ¬W.1 ≤ r.submodule.dualCoannihilator :=
  exists_grassmannian_point_not_mem_not_le_covectorKernel 𝔽 V p r
    (by omega) (by omega)

/-- In the target range the point and hyperplane indicators can
simultaneously take value zero.  This is the terminal form in which the new
geometric primitive is consumed by the separation matrix. -/
theorem exists_grassmannian_pointIndicator_eq_zero_and_hyperplaneIndicator_eq_zero
    [FiniteDimensional 𝔽 V] {k : ℕ} (p : Point 𝔽 V) (r : Covector 𝔽 V)
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      pointIndicator 𝔽 V p W = 0 ∧ hyperplaneIndicator 𝔽 V r W = 0 := by
  obtain ⟨W, hpW, hWr⟩ :=
    exists_grassmannian_point_not_mem_not_le_covectorKernel_of_targetRange
      𝔽 V p r h2k hkV
  exact ⟨W, (pointIndicator_eq_zero_iff 𝔽 V p W).2 hpW,
    (hyperplaneIndicator_eq_zero_iff 𝔽 V r W).2 hWr⟩

/-- Two projective hyperplanes have a common `k`-subspace when two ambient
dimensions are available. -/
theorem exists_grassmannian_le_two_covectorKernels
    [FiniteDimensional 𝔽 V] {k : ℕ} (r s : Covector 𝔽 V)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      W.1 ≤ r.submodule.dualCoannihilator ∧
        W.1 ≤ s.submodule.dualCoannihilator := by
  let H : Submodule 𝔽 V := r.submodule.dualCoannihilator
  let K : Submodule 𝔽 V := s.submodule.dualCoannihilator
  have hH : Module.finrank 𝔽 H + 1 = Module.finrank 𝔽 V := by
    simpa [H] using finrank_covectorKernel_add_one 𝔽 V r
  have hK : Module.finrank 𝔽 K + 1 = Module.finrank 𝔽 V := by
    simpa [K] using finrank_covectorKernel_add_one 𝔽 V s
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq H K
  have hsup : Module.finrank 𝔽 (H ⊔ K : Submodule 𝔽 V) ≤
      Module.finrank 𝔽 V :=
    Submodule.finrank_le (H ⊔ K)
  have hkInf : k ≤ Module.finrank 𝔽 (H ⊓ K : Submodule 𝔽 V) := by
    omega
  obtain ⟨D, hD⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽
      (H ⊓ K : Submodule 𝔽 V) k hkInf
  let W := Restriction.includeGrassmannian (H ⊓ K : Submodule 𝔽 V)
    (⟨D, hD⟩ : Grassmannian 𝔽 (H ⊓ K : Submodule 𝔽 V) k)
  have hWInf : W.1 ≤ H ⊓ K :=
    Restriction.includeGrassmannian_le (H ⊓ K : Submodule 𝔽 V) ⟨D, hD⟩
  exact ⟨W, hWInf.trans inf_le_left, hWInf.trans inf_le_right⟩

/-- Two points can be required simultaneously in the test subspace. -/
theorem exists_grassmannian_containing_two_points [FiniteDimensional 𝔽 V]
    {k : ℕ} (p q : Point 𝔽 V) (h2k : 2 ≤ k)
    (hkV : k ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      memSubspace 𝔽 V p W.1 ∧ memSubspace 𝔽 V q W.1 :=
  GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension 𝔽 V
    (GrassmannGraph.hasSubspaceExtension_finiteDimensional 𝔽 V)
    h2k hkV p q

/-- A point indicator and a hyperplane indicator can always be separated in
the target range. -/
theorem point_separates_hyperplane [FiniteDimensional 𝔽 V] {k : ℕ}
    (p : Point 𝔽 V) (r : Covector 𝔽 V) (h2k : 2 ≤ k)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      pointIndicator 𝔽 V p W ≠ hyperplaneIndicator 𝔽 V r W := by
  obtain ⟨W, hpW, hWH⟩ :=
    exists_grassmannian_point_mem_not_le_covectorKernel 𝔽 V p r h2k (by omega)
  exact ⟨W,
    pointIndicator_ne_hyperplaneIndicator_of_mem_of_not_le
      𝔽 V p r W hpW hWH⟩

/-- A point indicator and a complemented point indicator have different
values on a subspace containing both points. -/
theorem point_separates_pointComplement [FiniteDimensional 𝔽 V] {k : ℕ}
    (p q : Point 𝔽 V) (h2k : 2 ≤ k)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      pointIndicator 𝔽 V p W ≠ 1 - pointIndicator 𝔽 V q W := by
  obtain ⟨W, hpW, hqW⟩ :=
    exists_grassmannian_containing_two_points 𝔽 V p q h2k (by omega)
  exact ⟨W, by simp [pointIndicator, hpW, hqW]⟩

/-- A complemented hyperplane indicator and a hyperplane indicator differ on
a common subspace of the two kernels. -/
theorem hyperplaneComplement_separates_hyperplane
    [FiniteDimensional 𝔽 V] {k : ℕ} (r s : Covector 𝔽 V)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      1 - hyperplaneIndicator 𝔽 V r W ≠ hyperplaneIndicator 𝔽 V s W := by
  obtain ⟨W, hWr, hWs⟩ :=
    exists_grassmannian_le_two_covectorKernels 𝔽 V r s hkV
  exact ⟨W, by simp [hyperplaneIndicator, hWr, hWs]⟩

/-- Complemented hyperplane and complemented point coordinates are separated
by the `(1,0)` point/hyperplane incidence pattern. -/
theorem hyperplaneComplement_separates_pointComplement
    [FiniteDimensional 𝔽 V] {k : ℕ} (r : Covector 𝔽 V)
    (p : Point 𝔽 V) (h2k : 2 ≤ k)
    (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    ∃ W : Grassmannian 𝔽 V k,
      1 - hyperplaneIndicator 𝔽 V r W ≠ 1 - pointIndicator 𝔽 V p W := by
  obtain ⟨W, hpW, hWr⟩ :=
    exists_grassmannian_point_mem_not_le_covectorKernel 𝔽 V p r h2k (by omega)
  exact ⟨W, by simp [pointIndicator, hyperplaneIndicator, hpW, hWr]⟩

/-! ## First rows of the separation matrix -/

/-- Under the target dimension bounds, the zero form is separated from every
negative-polarity form. -/
theorem zero_separates_negative [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V)
    (s : TrivialForm 𝔽 V k)
    (hs : polarity 𝔽 V s = RestrictionPolarity.negative) :
    ∃ W : Grassmannian 𝔽 V k,
      eval (𝔽 := 𝔽) (V := V) (.zero : TrivialForm 𝔽 V k) W ≠
        eval (𝔽 := 𝔽) (V := V) s W := by
  cases s with
  | zero => simp [polarity] at hs
  | one =>
      obtain ⟨W, hW⟩ :=
        GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽 V k (by omega)
      exact ⟨⟨W, hW⟩, by simp [eval]⟩
  | point p => simp [polarity] at hs
  | pointComplement p =>
      obtain ⟨W, hpW⟩ :=
        exists_grassmannian_omitting_point 𝔽 V (k := k) p (by omega)
      exact ⟨W, by simp [eval, pointIndicator, hpW]⟩
  | hyperplane r =>
      obtain ⟨W, hWH⟩ :=
        exists_grassmannian_le_covectorKernel 𝔽 V (k := k) r (by omega)
      exact ⟨W, by simp [eval, hyperplaneIndicator, hWH]⟩
  | hyperplaneComplement r => simp [polarity] at hs
  | pointHyperplane p r hpr =>
      obtain ⟨W, hpW⟩ :=
        exists_grassmannian_containing_point 𝔽 V (k := k) p
          (by omega) (by omega)
      have hWH : ¬W.1 ≤ r.submodule.dualCoannihilator :=
        fun h => hpr (hpW.trans h)
      exact ⟨W, by simp [eval, pointIndicator, hyperplaneIndicator, hpW, hWH]⟩
  | pointHyperplaneComplement p r hpr => simp [polarity] at hs

/-- Dually, every positive-polarity form is separated from the constant-one
form. -/
theorem positive_separates_one [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V)
    (t : TrivialForm 𝔽 V k)
    (ht : polarity 𝔽 V t = RestrictionPolarity.positive) :
    ∃ W : Grassmannian 𝔽 V k,
      eval (𝔽 := 𝔽) (V := V) t W ≠
        eval (𝔽 := 𝔽) (V := V) (.one : TrivialForm 𝔽 V k) W := by
  cases t with
  | zero =>
      obtain ⟨W, hW⟩ :=
        GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional 𝔽 V k (by omega)
      exact ⟨⟨W, hW⟩, by simp [eval]⟩
  | one => simp [polarity] at ht
  | point p =>
      obtain ⟨W, hpW⟩ :=
        exists_grassmannian_omitting_point 𝔽 V (k := k) p (by omega)
      exact ⟨W, by simp [eval, pointIndicator, hpW]⟩
  | pointComplement p => simp [polarity] at ht
  | hyperplane r => simp [polarity] at ht
  | hyperplaneComplement r =>
      obtain ⟨W, hWH⟩ :=
        exists_grassmannian_le_covectorKernel 𝔽 V (k := k) r (by omega)
      exact ⟨W, by simp [eval, hyperplaneIndicator, hWH]⟩
  | pointHyperplane p r hpr => simp [polarity] at ht
  | pointHyperplaneComplement p r hpr =>
      obtain ⟨W, hpW⟩ :=
        exists_grassmannian_containing_point 𝔽 V (k := k) p
          (by omega) (by omega)
      have hWH : ¬W.1 ≤ r.submodule.dualCoannihilator :=
        fun h => hpr (hpW.trans h)
      exact ⟨W, by simp [eval, pointIndicator, hyperplaneIndicator, hpW, hWH]⟩

/-! ## Completion of the separation matrix -/

/-- Every positive-polarity form is separated from every negative-polarity
form in the target dimension range. -/
theorem positive_separates_negative [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V)
    (t s : TrivialForm 𝔽 V k)
    (ht : polarity 𝔽 V t = RestrictionPolarity.positive)
    (hs : polarity 𝔽 V s = RestrictionPolarity.negative) :
    ∃ W : Grassmannian 𝔽 V k,
      eval (𝔽 := 𝔽) (V := V) t W ≠ eval (𝔽 := 𝔽) (V := V) s W := by
  cases t with
  | zero =>
      exact zero_separates_negative 𝔽 V h2k hkV s hs
  | one => simp [polarity] at ht
  | point p =>
      cases s with
      | zero => simp [polarity] at hs
      | one =>
          exact positive_separates_one 𝔽 V h2k hkV (.point p) ht
      | point q => simp [polarity] at hs
      | pointComplement q =>
          simpa [eval] using point_separates_pointComplement 𝔽 V p q h2k hkV
      | hyperplane r =>
          simpa [eval] using point_separates_hyperplane 𝔽 V p r h2k hkV
      | hyperplaneComplement r => simp [polarity] at hs
      | pointHyperplane q r hqr =>
          obtain ⟨W, hpW, hWr⟩ :=
            exists_grassmannian_point_not_mem_le_covectorKernel
              𝔽 V p r hkV
          have hqW : ¬memSubspace 𝔽 V q W.1 :=
            fun h ↦ hqr (h.trans hWr)
          exact ⟨W, by
            simp [eval, pointIndicator, hyperplaneIndicator, hpW, hqW, hWr]⟩
      | pointHyperplaneComplement q r hqr => simp [polarity] at hs
  | pointComplement p => simp [polarity] at ht
  | hyperplane r => simp [polarity] at ht
  | hyperplaneComplement r =>
      cases s with
      | zero => simp [polarity] at hs
      | one =>
          exact positive_separates_one 𝔽 V h2k hkV (.hyperplaneComplement r) ht
      | point q => simp [polarity] at hs
      | pointComplement q =>
          obtain ⟨W, hW⟩ := point_separates_hyperplane 𝔽 V q r h2k hkV
          refine ⟨W, ?_⟩
          simp only [eval]
          intro heq
          apply hW
          linarith
      | hyperplane s =>
          simpa [eval] using
            hyperplaneComplement_separates_hyperplane 𝔽 V r s hkV
      | hyperplaneComplement s => simp [polarity] at hs
      | pointHyperplane q s hqs =>
          obtain ⟨W, hWr, hWs⟩ :=
            exists_grassmannian_le_two_covectorKernels 𝔽 V r s hkV
          have hqW : ¬memSubspace 𝔽 V q W.1 :=
            fun h ↦ hqs (h.trans hWs)
          exact ⟨W, by
            simp [eval, pointIndicator, hyperplaneIndicator, hWr, hWs, hqW]⟩
      | pointHyperplaneComplement q s hqs => simp [polarity] at hs
  | pointHyperplane p r hpr => simp [polarity] at ht
  | pointHyperplaneComplement p r hpr =>
      cases s with
      | zero => simp [polarity] at hs
      | one =>
          exact positive_separates_one 𝔽 V h2k hkV
            (.pointHyperplaneComplement p r hpr) ht
      | point q => simp [polarity] at hs
      | pointComplement q =>
          obtain ⟨W, hqW, hWr⟩ :=
            exists_grassmannian_point_not_mem_le_covectorKernel
              𝔽 V q r hkV
          have hpW : ¬memSubspace 𝔽 V p W.1 :=
            fun h ↦ hpr (h.trans hWr)
          exact ⟨W, by
            simp [eval, pointIndicator, hyperplaneIndicator, hpW, hqW, hWr]⟩
      | hyperplane s =>
          obtain ⟨W, hWr, hWs⟩ :=
            exists_grassmannian_le_two_covectorKernels 𝔽 V r s hkV
          have hpW : ¬memSubspace 𝔽 V p W.1 :=
            fun h ↦ hpr (h.trans hWr)
          exact ⟨W, by
            simp [eval, pointIndicator, hyperplaneIndicator, hpW, hWr, hWs]⟩
      | hyperplaneComplement s => simp [polarity] at hs
      | pointHyperplane q s hqs =>
          obtain ⟨W, hWr, hWs⟩ :=
            exists_grassmannian_le_two_covectorKernels 𝔽 V r s hkV
          have hpW : ¬memSubspace 𝔽 V p W.1 :=
            fun h ↦ hpr (h.trans hWr)
          have hqW : ¬memSubspace 𝔽 V q W.1 :=
            fun h ↦ hqs (h.trans hWs)
          exact ⟨W, by
            simp [eval, pointIndicator, hyperplaneIndicator,
              hpW, hqW, hWr, hWs]⟩
      | pointHyperplaneComplement q s hqs => simp [polarity] at hs

/-- The numerical range implies the geometric separation statement, with no
remaining geometric hypothesis. -/
theorem oppositePolaritySeparated_of_dimensionBounds
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    OppositePolaritySeparated 𝔽 V k := by
  intro t s hpol
  cases ht : polarity 𝔽 V t with
  | positive =>
      cases hs : polarity 𝔽 V s with
      | positive => exact False.elim (hpol (ht.trans hs.symm))
      | negative =>
          exact positive_separates_negative 𝔽 V h2k hkV t s ht hs
  | negative =>
      cases hs : polarity 𝔽 V s with
      | positive =>
          obtain ⟨W, hW⟩ :=
            positive_separates_negative 𝔽 V h2k hkV s t hs ht
          exact ⟨W, hW.symm⟩
      | negative => exact False.elim (hpol (ht.trans hs.symm))

/-- The promised geometric separation package follows from its two numerical
bounds. -/
theorem geometricSeparationHypothesis_of_dimensionBounds
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    GeometricSeparationHypothesis 𝔽 V k where
  two_le := h2k
  add_two_le_finrank := hkV
  separates := oppositePolaritySeparated_of_dimensionBounds 𝔽 V h2k hkV

/-- In the target dimension range, polarity is an invariant of the function
represented by a trivial form. -/
theorem polarityUnique_of_dimensionBounds [FiniteDimensional 𝔽 V] {k : ℕ}
    (h2k : 2 ≤ k) (hkV : k + 2 ≤ Module.finrank 𝔽 V) :
    PolarityUnique 𝔽 V k :=
  (geometricSeparationHypothesis_of_dimensionBounds 𝔽 V h2k hkV).polarityUnique

end TrivialForm

namespace RestrictionTable

variable {𝔽 V}
variable {k n : ℕ} {f : Grassmannian 𝔽 V k → ℝ}

/-- Edge comparison after both restrictions have been transported to one
model of the common intersection.  The transport and polarity-preservation
statements remain explicit hypotheses; uniqueness supplies the final step. -/
theorem edgePolarity_eq_of_common_presentations
    (data : LocalClassification (n := n) 𝔽 V f)
    {W W' : Grassmannian 𝔽 V n}
    (_hWW' : GrassmannGraph.Adjacent 𝔽 V W W')
    (left right : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k)
    (hunique : TrivialForm.PolarityUnique 𝔽
      (leftIntersection 𝔽 V W W') k)
    (heval : TrivialForm.EvaluationsEqual 𝔽
      (leftIntersection 𝔽 V W W') left right)
    (hleft : data.localPolarity W =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') left)
    (hright : data.localPolarity W' =
      TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') right) :
    data.localPolarity W = data.localPolarity W' := by
  calc
    data.localPolarity W =
        TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') left := hleft
    _ = TrivialForm.polarity 𝔽 (leftIntersection 𝔽 V W W') right :=
      hunique left right heval
    _ = data.localPolarity W' := hright.symm

/-- A family of common-intersection presentations turns polarity uniqueness
into the edge invariant consumed by the connectivity argument.

The right restriction is assumed already transported to `leftIntersection`;
constructing that transport is a separate linear-equivalence lemma. -/
theorem edgePolarityInvariant_of_common_presentations
    (data : LocalClassification (n := n) 𝔽 V f)
    (hunique : ∀ W W' : Grassmannian 𝔽 V n,
      TrivialForm.PolarityUnique 𝔽 (leftIntersection 𝔽 V W W') k)
    (hcommon : ∀ ⦃W W' : Grassmannian 𝔽 V n⦄,
      GrassmannGraph.Adjacent 𝔽 V W W' →
        ∃ left right : TrivialForm 𝔽 (leftIntersection 𝔽 V W W') k,
          TrivialForm.EvaluationsEqual 𝔽
              (leftIntersection 𝔽 V W W') left right ∧
            data.localPolarity W =
              TrivialForm.polarity 𝔽
                (leftIntersection 𝔽 V W W') left ∧
            data.localPolarity W' =
              TrivialForm.polarity 𝔽
                (leftIntersection 𝔽 V W W') right) :
    data.EdgePolarityInvariant := by
  intro W W' hWW'
  obtain ⟨left, right, heval, hleft, hright⟩ := hcommon hWW'
  exact edgePolarity_eq_of_common_presentations data hWW' left right
    (hunique W W') heval hleft hright

end RestrictionTable

end GrassmannDegreeOne
