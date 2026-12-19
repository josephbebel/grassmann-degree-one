import GrassmannDegreeOne.Restriction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option linter.style.haveILetI false

/-!
# Connectivity infrastructure for Grassmann graphs

This file isolates the graph-theoretic part of the restriction/propagation
argument.  Besides the full Grassmann graph, it defines the two induced graphs
used in the paper: subspaces containing a fixed projective point and subspaces
on which a fixed projective covector does not vanish.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace GrassmannGraph

/-- Two distinct `k`-subspaces are adjacent when their intersection has
codimension one in each of them. -/
def Adjacent {k : ℕ} (W W' : Grassmannian 𝔽 V k) : Prop :=
  W ≠ W' ∧
    Module.finrank 𝔽 ((W.val) ⊓ (W'.val) : Submodule 𝔽 V) + 1 = k

theorem adjacent_symm {k : ℕ} :
    Std.Symm (Adjacent 𝔽 V (k := k)) := by
  refine ⟨?_⟩
  intro W W' h
  refine ⟨h.1.symm, ?_⟩
  rw [inf_comm (W'.val) (W.val)]
  exact h.2

theorem adjacent_irrefl {k : ℕ} :
    Std.Irrefl (Adjacent 𝔽 V (k := k)) :=
  ⟨fun _ h => h.1 rfl⟩

/-- The Grassmann graph on the `k`-dimensional subspaces of `V`. -/
def graph (k : ℕ) : SimpleGraph (Grassmannian 𝔽 V k) where
  Adj := Adjacent 𝔽 V
  symm := adjacent_symm 𝔽 V
  loopless := adjacent_irrefl 𝔽 V

@[simp]
theorem graph_adj {k : ℕ} {W W' : Grassmannian 𝔽 V k} :
    (graph 𝔽 V k).Adj W W' ↔ Adjacent 𝔽 V W W' :=
  Iff.rfl

/-- Vertices containing a prescribed projective point. -/
def fixedPointSet {k : ℕ} (p : Point 𝔽 V) :
    Set (Grassmannian 𝔽 V k) :=
  {W | memSubspace 𝔽 V p W.1}

/-- The induced Grassmann graph on the `k`-subspaces containing `p`. -/
def fixedPointGraph {k : ℕ} (p : Point 𝔽 V) :
    SimpleGraph (fixedPointSet 𝔽 V (k := k) p) :=
  (graph 𝔽 V k).induce (fixedPointSet 𝔽 V p)

/-- Forget that a vertex contains the fixed point. -/
def fixedPointHom {k : ℕ} (p : Point 𝔽 V) :
    fixedPointGraph 𝔽 V (k := k) p →g graph 𝔽 V k where
  toFun W := W.1
  map_rel' := fun h => h

/-- Vertices on which a projective covector does not vanish.  The existential
point formulation is tailored to the connectivity proof. -/
def nonvanishingSet {k : ℕ} (r : Covector 𝔽 V) :
    Set (Grassmannian 𝔽 V k) :=
  {W | ∃ p : Point 𝔽 V,
    memSubspace 𝔽 V p W.1 ∧ ¬Incident 𝔽 V p r}

/-- The induced graph on subspaces not contained in the hyperplane represented
by `r`. -/
def nonvanishingGraph {k : ℕ} (r : Covector 𝔽 V) :
    SimpleGraph (nonvanishingSet 𝔽 V (k := k) r) :=
  (graph 𝔽 V k).induce (nonvanishingSet 𝔽 V r)

/-- A fixed-point graph maps into every compatible nonvanishing-covector graph. -/
def fixedPointToNonvanishingHom {k : ℕ} (p : Point 𝔽 V)
    (r : Covector 𝔽 V) (hpr : ¬Incident 𝔽 V p r) :
    fixedPointGraph 𝔽 V (k := k) p →g
      nonvanishingGraph 𝔽 V (k := k) r where
  toFun W := ⟨W.1, p, W.2, hpr⟩
  map_rel' := fun h => h

/-- Any invariant preserved across edges of a preconnected graph is constant. -/
theorem eq_of_preconnected_of_adjacent
    {X A : Type*} {G : SimpleGraph X} (hG : G.Preconnected)
    (a : X → A) (ha : ∀ ⦃x y⦄, G.Adj x y → a x = a y)
    (x y : X) : a x = a y := by
  have hxy := (G.reachable_iff_reflTransGen x y).mp (hG x y)
  induction hxy with
  | refl => rfl
  | tail hreach hadj ih => exact ih.trans (ha hadj)

/-- The geometric extension property needed to connect two fixed-point pieces:
every pair of projective points lies in a common `k`-subspace. -/
def HasPairPointExtension (k : ℕ) : Prop :=
  ∀ p p' : Point 𝔽 V, ∃ W : Grassmannian 𝔽 V k,
    memSubspace 𝔽 V p W.1 ∧ memSubspace 𝔽 V p' W.1

/-- Every small subspace can be enlarged to any intermediate prescribed
dimension.  This is the linear-algebra extension principle from which the
pair-point hub used in the connectivity proof follows. -/
def HasSubspaceExtension : Prop :=
  ∀ (N : Submodule 𝔽 V) (k : ℕ),
    Module.finrank 𝔽 N ≤ k → k ≤ Module.finrank 𝔽 V →
      ∃ W : Submodule 𝔽 V, N ≤ W ∧ Module.finrank 𝔽 W = k

/-- The small basis-selection lemma underlying prescribed-rank extension.
For a finite-dimensional space it follows by taking `Basis.ofVectorSpace`,
choosing `d` basis indices with `Finset.exists_subset_card_eq`, and
spanning the corresponding basis vectors. -/
def HasAllSubspaceDimensions : Prop :=
  ∀ d : ℕ, d ≤ Module.finrank 𝔽 V →
    ∃ D : Submodule 𝔽 V, Module.finrank 𝔽 D = d

/-- Finite-dimensional vector spaces contain subspaces of every dimension up
to their finrank.  The construction literally selects the required number of
vectors from a basis. -/
theorem hasAllSubspaceDimensions_finiteDimensional [FiniteDimensional 𝔽 V] :
    HasAllSubspaceDimensions 𝔽 V := by
  classical
  intro d hd
  let b := Module.Basis.ofVectorSpace 𝔽 V
  have hdcard : d ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex 𝔽 V) := by
    rw [← Module.finrank_eq_card_basis b]
    exact hd
  obtain ⟨s, _, hs⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ) hdcard
  let v : s → V := fun i => b i.1
  have hv : LinearIndependent 𝔽 v :=
    b.linearIndependent.comp (fun i : s => i.1) Subtype.val_injective
  refine ⟨Submodule.span 𝔽 (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_coe, hs]

/-- If every complement contains subspaces of all possible dimensions, then
arbitrary subspaces extend to prescribed intermediate dimensions.  This
separates the basis/cardinality selection from the lattice calculation. -/
theorem hasSubspaceExtension_of_allDimensions [FiniteDimensional 𝔽 V]
    (hall : ∀ Q : Submodule 𝔽 V, HasAllSubspaceDimensions 𝔽 Q) :
    HasSubspaceExtension 𝔽 V := by
  intro N k hNk hkV
  obtain ⟨Q, hQ⟩ := N.exists_isCompl
  let d := k - Module.finrank 𝔽 N
  have hdQ : d ≤ Module.finrank 𝔽 Q := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hQ
    omega
  obtain ⟨D, hD⟩ := hall Q d hdQ
  let D' : Submodule 𝔽 V := D.map Q.subtype
  have hD'Q : D' ≤ Q := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hD'dim : Module.finrank 𝔽 D' = d := by
    exact (Submodule.finrank_map_subtype_eq Q D).trans hD
  have hdisj : Disjoint N D' := hQ.disjoint.mono_right hD'Q
  refine ⟨N ⊔ D', le_sup_left, ?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq N D'
  rw [hdisj.eq_bot, finrank_bot, add_zero, hD'dim] at hdim
  omega

theorem hasSubspaceExtension_finiteDimensional [FiniteDimensional 𝔽 V] :
    HasSubspaceExtension 𝔽 V :=
  hasSubspaceExtension_of_allDimensions 𝔽 V fun Q =>
    hasAllSubspaceDimensions_finiteDimensional 𝔽 Q

/-- Extending arbitrary subspaces to a prescribed dimension supplies the hub
containing any two projective points. -/
theorem hasPairPointExtension_of_hasSubspaceExtension
    (hext : HasSubspaceExtension 𝔽 V) {k : ℕ} (h2k : 2 ≤ k)
    (hkV : k ≤ Module.finrank 𝔽 V) : HasPairPointExtension 𝔽 V k := by
  intro p p'
  let N := p.submodule ⊔ p'.submodule
  have hN : Module.finrank 𝔽 N ≤ k := by
    calc
      Module.finrank 𝔽 N ≤
          Module.finrank 𝔽 p.submodule + Module.finrank 𝔽 p'.submodule :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = 2 := by rw [p.finrank_submodule, p'.finrank_submodule]
      _ ≤ k := h2k
  obtain ⟨W, hNW, hW⟩ := hext N k hN hkV
  refine ⟨⟨W, hW⟩, ?_, ?_⟩
  · exact (show p.submodule ≤ N from le_sup_left).trans hNW
  · exact (show p'.submodule ≤ N from le_sup_right).trans hNW

/-- Connectivity of all fixed-point induced Grassmann graphs.  This is the
quotient-space form of ordinary Grassmann-graph connectivity. -/
def FixedPointGraphsPreconnected (k : ℕ) : Prop :=
  ∀ p : Point 𝔽 V, (fixedPointGraph 𝔽 V (k := k) p).Preconnected

/-- The correspondence theorem for submodules should identify the fixed-point
graph at `p` with the `(k-1)`-Grassmann graph of the quotient by `p`.

This proposition isolates the only API-sensitive part of that construction:
`Submodule.comapMkQRelIso` gives the underlying order equivalence, while
rank-nullity gives the dimension shift and preservation of intersection ranks.
-/
def HasFixedPointQuotientIso (k : ℕ) : Prop :=
  ∀ p : Point 𝔽 V,
    Nonempty
      (fixedPointGraph 𝔽 V (k := k) p ≃g
        graph 𝔽 (V ⧸ p.submodule) (k - 1))

/-- The dimension formula needed by the quotient graph isomorphism.  It is the
rank-nullity statement for the quotient map restricted to the preimage of `S`.
Keeping it named makes the eventual mathlib API proof independent of the graph
construction. -/
def HasQuotientFinrankFormula : Prop :=
  ∀ (P : Submodule 𝔽 V) (S : Submodule 𝔽 (V ⧸ P)),
    Module.finrank 𝔽 (S.comap P.mkQ) =
      Module.finrank 𝔽 P + Module.finrank 𝔽 S

/-- Rank-nullity for the quotient map restricted to the preimage of `S`. -/
theorem quotientFinrankFormula [FiniteDimensional 𝔽 V] :
    HasQuotientFinrankFormula 𝔽 V := by
  intro P S
  let H : Submodule 𝔽 V := S.comap P.mkQ
  let f : H →ₗ[𝔽] V ⧸ P := P.mkQ.domRestrict H
  have hPH : P ≤ H := Submodule.le_comap_mkQ P S
  have hrange : LinearMap.range f = S := by
    change LinearMap.range (P.mkQ.domRestrict H) = S
    rw [LinearMap.range_domRestrict]
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_mkQ]
    exact le_top
  have hker : LinearMap.ker f = P.comap H.subtype := by
    change LinearMap.ker (P.mkQ.domRestrict H) = P.comap H.subtype
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hkerDim : Module.finrank 𝔽 (LinearMap.ker f) = Module.finrank 𝔽 P := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hPH).finrank_eq
  have hnullity := f.finrank_range_add_finrank_ker
  rw [hrange, hkerDim] at hnullity
  change Module.finrank 𝔽 H = _
  omega

/-- The correspondence theorem, restricted to the appropriate Grassmannian
levels.  A `(k-1)`-subspace of `V/p` pulls back to a `k`-subspace of `V`
containing `p`. -/
noncomputable def quotientFixedPointEquiv [FiniteDimensional 𝔽 V]
    {k : ℕ} (hk : 0 < k) (p : Point 𝔽 V) :
    Grassmannian 𝔽 (V ⧸ p.submodule) (k - 1) ≃
      fixedPointSet 𝔽 V (k := k) p where
  toFun S := by
    let H := S.1.comap p.submodule.mkQ
    have hH : Module.finrank 𝔽 H = k := by
      have hdim := quotientFinrankFormula 𝔽 V p.submodule S.1
      rw [p.finrank_submodule, S.2] at hdim
      exact hdim.trans (Nat.add_sub_of_le hk)
    exact ⟨⟨H, hH⟩, Submodule.le_comap_mkQ _ _⟩
  invFun W := by
    let S := (Submodule.comapMkQRelIso p.submodule).symm ⟨W.1.1, W.2⟩
    have hS : Module.finrank 𝔽 S = k - 1 := by
      have hdim := quotientFinrankFormula 𝔽 V p.submodule S
      have hcomap : S.comap p.submodule.mkQ = W.1.1 :=
        congrArg Subtype.val
          ((Submodule.comapMkQRelIso p.submodule).apply_symm_apply ⟨W.1.1, W.2⟩)
      rw [hcomap, W.1.2, p.finrank_submodule] at hdim
      omega
    exact ⟨S, hS⟩
  left_inv S := by
    apply Subtype.ext
    change
      (Submodule.comapMkQRelIso p.submodule).symm
          ((Submodule.comapMkQRelIso p.submodule) S.1) = S.1
    exact (Submodule.comapMkQRelIso p.submodule).symm_apply_apply S.1
  right_inv W := by
    apply Subtype.ext
    apply Subtype.ext
    change
      ((Submodule.comapMkQRelIso p.submodule)
        ((Submodule.comapMkQRelIso p.submodule).symm
          ⟨W.1.1, W.2⟩)).1 = W.1.1
    exact congrArg Subtype.val
      ((Submodule.comapMkQRelIso p.submodule).apply_symm_apply ⟨W.1.1, W.2⟩)

/-- The quotient correspondence preserves Grassmann adjacency. -/
noncomputable def quotientFixedPointGraphIso [FiniteDimensional 𝔽 V]
    {k : ℕ} (hk : 0 < k) (p : Point 𝔽 V) :
    graph 𝔽 (V ⧸ p.submodule) (k - 1) ≃g
      fixedPointGraph 𝔽 V (k := k) p where
  toEquiv := quotientFixedPointEquiv 𝔽 V hk p
  map_rel_iff' := by
    intro S T
    change Adjacent 𝔽 V _ _ ↔ Adjacent 𝔽 (V ⧸ p.submodule) S T
    have hinj : Function.Injective
        (fun U => (quotientFixedPointEquiv 𝔽 V hk p U).1) := by
      intro U U' hUU'
      apply (quotientFixedPointEquiv 𝔽 V hk p).injective
      exact Subtype.ext hUU'
    have hne :
        ((quotientFixedPointEquiv 𝔽 V hk p S).1 ≠
          (quotientFixedPointEquiv 𝔽 V hk p T).1) ↔ S ≠ T :=
      hinj.ne_iff
    have hdim := quotientFinrankFormula 𝔽 V p.submodule
      ((S.1) ⊓ (T.1) : Submodule 𝔽 (V ⧸ p.submodule))
    rw [p.finrank_submodule, Submodule.comap_inf] at hdim
    constructor
    · rintro ⟨hST, hinter⟩
      refine ⟨hne.mp hST, ?_⟩
      change Module.finrank 𝔽
        (S.1.comap p.submodule.mkQ ⊓ T.1.comap p.submodule.mkQ :
          Submodule 𝔽 V) + 1 = k at hinter
      rw [hdim] at hinter
      change Module.finrank 𝔽
        ((S.1) ⊓ (T.1) : Submodule 𝔽 (V ⧸ p.submodule)) + 1 = k - 1
      apply Nat.eq_sub_of_add_eq
      simpa [add_comm] using hinter
    · rintro ⟨hST, hinter⟩
      refine ⟨hne.mpr hST, ?_⟩
      change Module.finrank 𝔽
        ((S.1) ⊓ (T.1) : Submodule 𝔽 (V ⧸ p.submodule)) + 1 = k - 1 at hinter
      change Module.finrank 𝔽
        (S.1.comap p.submodule.mkQ ⊓ T.1.comap p.submodule.mkQ :
          Submodule 𝔽 V) + 1 = k
      rw [hdim]
      calc
        (1 + Module.finrank 𝔽
            ((S.1) ⊓ (T.1) : Submodule 𝔽 (V ⧸ p.submodule))) + 1 =
            1 + (Module.finrank 𝔽
              ((S.1) ⊓ (T.1) : Submodule 𝔽 (V ⧸ p.submodule)) + 1) := by
              rw [add_assoc]
        _ = 1 + (k - 1) := by rw [hinter]
        _ = k := Nat.add_sub_of_le hk

theorem hasFixedPointQuotientIso_finiteDimensional
    [FiniteDimensional 𝔽 V] {k : ℕ} (hk : 0 < k) :
    HasFixedPointQuotientIso 𝔽 V k := by
  intro p
  exact ⟨(quotientFixedPointGraphIso 𝔽 V hk p).symm⟩

/-- Quotient Grassmann connectivity transfers to every fixed-point graph. -/
theorem fixedPointGraphsPreconnected_of_quotient
    {k : ℕ} (hiso : HasFixedPointQuotientIso 𝔽 V k)
    (hquot : ∀ p : Point 𝔽 V,
      (graph 𝔽 (V ⧸ p.submodule) (k - 1)).Preconnected) :
    FixedPointGraphsPreconnected 𝔽 V k := by
  intro p
  obtain ⟨e⟩ := hiso p
  exact e.preconnected_iff.mpr (hquot p)

/-- Every vertex contains a projective point.  This holds as soon as `k > 0`;
it is separated out because its proof uses the projectivization constructor. -/
def EverySubspaceHasPoint (k : ℕ) : Prop :=
  ∀ W : Grassmannian 𝔽 V k,
    ∃ p : Point 𝔽 V, memSubspace 𝔽 V p W.1

theorem everySubspaceHasPoint_of_pos {k : ℕ} (hk : 0 < k) :
    EverySubspaceHasPoint 𝔽 V k := by
  intro W
  haveI : Nontrivial W.1 := Module.nontrivial_of_finrank_pos (W.2 ▸ hk)
  obtain ⟨w, hw⟩ := exists_ne (0 : W.1)
  refine ⟨Projectivization.mk 𝔽 (w : V) (Subtype.coe_injective.ne hw), ?_⟩
  rw [memSubspace, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem]
  exact w.2

/-- Fixed-point connectivity plus pair-point extension connects the entire
Grassmann graph.  In the eventual induction on `k`, fixed-point connectivity is
obtained from the `(k-1)`-Grassmann graph of the quotient by the fixed point. -/
theorem graph_preconnected_of_fixedPoint
    {k : ℕ} (hpoint : EverySubspaceHasPoint 𝔽 V k)
    (hfixed : FixedPointGraphsPreconnected 𝔽 V k)
    (hext : HasPairPointExtension 𝔽 V k) :
    (graph 𝔽 V k).Preconnected := by
  intro A B
  obtain ⟨p, hpA⟩ := hpoint A
  obtain ⟨p', hpB⟩ := hpoint B
  obtain ⟨W, hpW, hp'W⟩ := hext p p'
  let Ap : fixedPointSet 𝔽 V (k := k) p := ⟨A, hpA⟩
  let Wp : fixedPointSet 𝔽 V (k := k) p := ⟨W, hpW⟩
  let Bp : fixedPointSet 𝔽 V (k := k) p' := ⟨B, hpB⟩
  let Wp' : fixedPointSet 𝔽 V (k := k) p' := ⟨W, hp'W⟩
  have hAW := (hfixed p Ap Wp).map (fixedPointHom 𝔽 V p)
  have hBW := (hfixed p' Bp Wp').map (fixedPointHom 𝔽 V p')
  exact hAW.trans hBW.symm

/-- The induction-ready form of Grassmann connectivity.  Once the quotient
correspondence is installed, connectivity at dimension `k-1` in all quotient
spaces yields connectivity at dimension `k`. -/
theorem graph_preconnected_of_quotients
    {k : ℕ} (hpoint : EverySubspaceHasPoint 𝔽 V k)
    (hext : HasPairPointExtension 𝔽 V k)
    (hiso : HasFixedPointQuotientIso 𝔽 V k)
    (hquot : ∀ p : Point 𝔽 V,
      (graph 𝔽 (V ⧸ p.submodule) (k - 1)).Preconnected) :
    (graph 𝔽 V k).Preconnected :=
  graph_preconnected_of_fixedPoint 𝔽 V hpoint
    (fixedPointGraphsPreconnected_of_quotient 𝔽 V hiso hquot) hext

/-- If all fixed-point pieces are connected and any two points extend to a
`k`-subspace, then the subspaces on which a covector is nonzero form a
connected induced graph.

This is the graph argument used verbatim in Proposition 3.1.
-/
theorem nonvanishingGraph_preconnected_of_fixedPoint
    {k : ℕ} (hfixed : FixedPointGraphsPreconnected 𝔽 V k)
    (hext : HasPairPointExtension 𝔽 V k) (r : Covector 𝔽 V) :
    (nonvanishingGraph 𝔽 V (k := k) r).Preconnected := by
  intro A B
  obtain ⟨p, hpA, hpr⟩ := A.2
  obtain ⟨p', hpB, hp'r⟩ := B.2
  obtain ⟨W, hpW, hp'W⟩ := hext p p'
  let Ap : fixedPointSet 𝔽 V (k := k) p := ⟨A.1, hpA⟩
  let Wp : fixedPointSet 𝔽 V (k := k) p := ⟨W, hpW⟩
  let Bp : fixedPointSet 𝔽 V (k := k) p' := ⟨B.1, hpB⟩
  let Wp' : fixedPointSet 𝔽 V (k := k) p' := ⟨W, hp'W⟩
  have hAW := (hfixed p Ap Wp).map
    (fixedPointToNonvanishingHom 𝔽 V p r hpr)
  have hBW := (hfixed p' Bp Wp').map
    (fixedPointToNonvanishingHom 𝔽 V p' r hp'r)
  exact hAW.trans hBW.symm

/-- The Grassmann graph is connected in every feasible dimension of a
finite-dimensional vector space.  The proof is by strong induction on `k`:
dimension zero is a singleton; dimension one is a complete graph; for
`k ≥ 2`, quotient connectivity supplies the fixed-point paths and prescribed
subspace extension supplies the pair-point hub. -/
theorem graph_preconnected_finiteDimensional (k : ℕ) :
    ∀ (WSp : Type*) [AddCommGroup WSp] [Module 𝔽 WSp]
      [FiniteDimensional 𝔽 WSp],
      k ≤ Module.finrank 𝔽 WSp → (graph 𝔽 WSp k).Preconnected := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro WSp _ _ _ hkW
      rcases k with _ | k
      · haveI : Subsingleton (Grassmannian 𝔽 WSp 0) :=
          ⟨fun A B => Subtype.ext <| by
            have hA : A.1 = ⊥ := Submodule.finrank_eq_zero.mp A.2
            have hB : B.1 = ⊥ := Submodule.finrank_eq_zero.mp B.2
            exact hA.trans hB.symm⟩
        exact SimpleGraph.Preconnected.of_subsingleton
      · by_cases hk0 : k = 0
        · subst k
          intro A B
          by_cases hAB : A = B
          · subst B
            exact SimpleGraph.Reachable.rfl
          · apply SimpleGraph.Adj.reachable
            refine ⟨hAB, ?_⟩
            have hinter :
                Module.finrank 𝔽 ((A.1) ⊓ (B.1) : Submodule 𝔽 WSp) = 0 := by
              have hleA :
                  Module.finrank 𝔽 ((A.1) ⊓ (B.1) : Submodule 𝔽 WSp) ≤ 1 := by
                exact (Submodule.finrank_mono inf_le_left).trans_eq A.2
              by_contra hne0
              have hone :
                  Module.finrank 𝔽 ((A.1) ⊓ (B.1) : Submodule 𝔽 WSp) = 1 := by
                omega
              have hIA : (A.1) ⊓ (B.1) = A.1 :=
                Submodule.eq_of_le_of_finrank_eq inf_le_left (hone.trans A.2.symm)
              have hIB : (A.1) ⊓ (B.1) = B.1 :=
                Submodule.eq_of_le_of_finrank_eq inf_le_right (hone.trans B.2.symm)
              exact hAB (Subtype.ext (hIA.symm.trans hIB))
            omega
        · have hkpos : 0 < k + 1 := Nat.succ_pos _
          have hk2 : 2 ≤ k + 1 := by omega
          apply graph_preconnected_of_quotients 𝔽 WSp
          · exact everySubspaceHasPoint_of_pos 𝔽 WSp hkpos
          · exact hasPairPointExtension_of_hasSubspaceExtension 𝔽 WSp
              (hasSubspaceExtension_finiteDimensional 𝔽 WSp) hk2 hkW
          · exact hasFixedPointQuotientIso_finiteDimensional 𝔽 WSp hkpos
          · intro p
            have hquotDim : k ≤ Module.finrank 𝔽 (WSp ⧸ p.submodule) := by
              have hdim := p.submodule.finrank_quotient_add_finrank
              rw [p.finrank_submodule] at hdim
              omega
            exact ih k (by omega) (WSp ⧸ p.submodule) hquotDim

/-! ## Propagation interfaces

The restriction table is deliberately kept out of this file.  Its output is
an edge statement: two adjacent ambient subspaces have the same local type.
The following theorem is the exact graph-theoretic bridge turning that local
statement into a global one.  In the application, `A` can be `Bool`, with the
two values denoting the paper's classes `C₊` and `C₋`.
-/

/-- A local invariant of `k`-subspaces which agrees on adjacent vertices is
globally constant.  This is the final connectivity step in the restriction
type argument. -/
theorem localInvariant_constant_finiteDimensional [FiniteDimensional 𝔽 V]
    {k : ℕ} (hkV : k ≤ Module.finrank 𝔽 V) {A : Type*}
    (localInvariant : Grassmannian 𝔽 V k → A)
    (edge_invariant : ∀ ⦃W W'⦄,
      Adjacent 𝔽 V W W' → localInvariant W = localInvariant W')
    (W W' : Grassmannian 𝔽 V k) :
    localInvariant W = localInvariant W' :=
  eq_of_preconnected_of_adjacent
    (graph_preconnected_finiteDimensional 𝔽 k V hkV)
    localInvariant edge_invariant W W'

/-- The corresponding propagation interface on the subspaces containing a
fixed point.  The restriction table supplies `edge_invariant`; quotient
connectivity supplies `hfixed`. -/
theorem localInvariant_constant_on_fixedPoint
    {k : ℕ} (hfixed : FixedPointGraphsPreconnected 𝔽 V k)
    (p : Point 𝔽 V) {A : Type*}
    (localInvariant : fixedPointSet 𝔽 V (k := k) p → A)
    (edge_invariant : ∀ ⦃W W'⦄,
      (fixedPointGraph 𝔽 V (k := k) p).Adj W W' →
        localInvariant W = localInvariant W')
    (W W' : fixedPointSet 𝔽 V (k := k) p) :
    localInvariant W = localInvariant W' :=
  eq_of_preconnected_of_adjacent (hfixed p)
    localInvariant edge_invariant W W'

/-- The corresponding propagation interface on the subspaces on which a
fixed covector is nonzero. -/
theorem localInvariant_constant_on_nonvanishing
    {k : ℕ} {r : Covector 𝔽 V}
    (hconn : (nonvanishingGraph 𝔽 V (k := k) r).Preconnected)
    {A : Type*}
    (localInvariant : nonvanishingSet 𝔽 V (k := k) r → A)
    (edge_invariant : ∀ ⦃W W'⦄,
      (nonvanishingGraph 𝔽 V (k := k) r).Adj W W' →
        localInvariant W = localInvariant W')
    (W W' : nonvanishingSet 𝔽 V (k := k) r) :
    localInvariant W = localInvariant W' :=
  eq_of_preconnected_of_adjacent hconn
    localInvariant edge_invariant W W'

end GrassmannGraph

end GrassmannDegreeOne
