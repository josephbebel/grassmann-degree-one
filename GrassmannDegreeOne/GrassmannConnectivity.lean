import GrassmannDegreeOne.Restriction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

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
  W ≠ W' ∧ Module.finrank 𝔽 (W.val ⊓ W'.val) + 1 = k

theorem adjacent_symm {k : ℕ} :
    Symmetric (Adjacent 𝔽 V (k := k)) := by
  intro W W' h
  refine ⟨h.1.symm, ?_⟩
  simpa [inf_comm] using h.2

theorem adjacent_irrefl {k : ℕ} :
    Irreflexive (Adjacent 𝔽 V (k := k)) :=
  fun W h => h.1 rfl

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
choosing `d` basis indices with `Finset.exists_subsuperset_card_eq`, and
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
  let b := Basis.ofVectorSpace 𝔽 V
  have hdcard : d ≤ Fintype.card (Basis.ofVectorSpaceIndex 𝔽 V) := by
    rw [← Module.finrank_eq_card_basis b]
    exact hd
  obtain ⟨s, _, hs⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ) hdcard
  let v : s → V := fun i => b i.1
  have hv : LinearIndependent 𝔽 v :=
    b.linearIndependent.comp (fun i : s => i.1) Subtype.val_injective
  refine ⟨Submodule.span 𝔽 (Set.range v), ?_⟩
  rw [Module.finrank_span_eq_card hv, Fintype.card_coe, hs]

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
  rw [hdisj.eq_bot, Module.finrank_bot, add_zero, hD'dim] at hdim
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
  letI : Nontrivial W.1 := Module.nontrivial_of_finrank_pos (W.2 ▸ hk)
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

end GrassmannGraph

end GrassmannDegreeOne
