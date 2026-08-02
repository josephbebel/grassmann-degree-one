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
