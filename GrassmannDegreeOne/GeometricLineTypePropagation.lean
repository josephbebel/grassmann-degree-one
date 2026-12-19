import GrassmannDegreeOne.GrassmannConnectivity

/-!
# Geometric propagation of a two-class line or plane type

This module isolates the geometric part of the line/plane classification in
Step 2.  Suppose every projective `k`-subspace is uniform in one of two
disjoint coefficient classes.  Intersecting containers have the same type,
adjacent containers intersect in a projective point when `k ≥ 2`, and the
Grassmann graph is connected.  Hence every container has the same type; since
every projective point extends to a `k`-subspace, all ambient coefficients lie
in one class.

The argument is stated for arbitrary `k ≥ 2`, simultaneously covering lines
(`k = 2`) and planes (`k = 3`).
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace GeometricTypePropagation

variable {A : Type*}

/-- Every coefficient belonging to the points of `W` satisfies `P`. -/
def ContainerAll {k : ℕ} (c : Point K V → A) (P : A → Prop)
    (W : Grassmannian K V k) : Prop :=
  ∀ p : Point K V, memSubspace K V p W.1 → P (c p)

/-- The exact non-geometric input to the propagation argument: the two
coefficient classes are disjoint, and every `k`-container is uniform in one
of them. -/
structure TwoClassContainerData {k : ℕ} (c : Point K V → A)
    (CPlus CMinus : A → Prop) : Prop where
  disjoint : ∀ x, ¬(CPlus x ∧ CMinus x)
  container_uniform : ∀ W : Grassmannian K V k,
    ContainerAll K V c CPlus W ∨ ContainerAll K V c CMinus W

inductive ContainerType where
  | plus
  | minus
  deriving DecidableEq

/-- Choose the positive type exactly when all coefficients on the container
are positive.  The local dichotomy supplies the negative case. -/
noncomputable def containerType {k : ℕ} (c : Point K V → A)
    (CPlus CMinus : A → Prop)
    (_D : TwoClassContainerData K V c CPlus CMinus (k := k))
    (W : Grassmannian K V k) : ContainerType := by
  classical
  exact if ContainerAll K V c CPlus W then .plus else .minus

theorem containerType_plus {k : ℕ} (c : Point K V → A)
    (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := k))
    (W : Grassmannian K V k)
    (hW : containerType K V c CPlus CMinus D W = .plus) :
    ContainerAll K V c CPlus W := by
  classical
  simpa [containerType] using hW

theorem containerType_minus {k : ℕ} (c : Point K V → A)
    (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := k))
    (W : Grassmannian K V k)
    (hW : containerType K V c CPlus CMinus D W = .minus) :
    ContainerAll K V c CMinus W := by
  classical
  have hnotPlus : ¬ContainerAll K V c CPlus W := by
    intro hplus
    simp [containerType, hplus] at hW
  exact (D.container_uniform W).resolve_left hnotPlus

/-- Containers sharing a projective point have the same type.  This is the
formal version of "intersecting lines have the same type". -/
theorem containerType_eq_of_commonPoint {k : ℕ}
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := k))
    {W W' : Grassmannian K V k} {p : Point K V}
    (hpW : memSubspace K V p W.1)
    (hpW' : memSubspace K V p W'.1) :
    containerType K V c CPlus CMinus D W =
      containerType K V c CPlus CMinus D W' := by
  by_contra hne
  cases hW : containerType K V c CPlus CMinus D W <;>
    cases hW' : containerType K V c CPlus CMinus D W'
  · exact hne (hW.trans hW'.symm)
  · have hplus := containerType_plus K V c CPlus CMinus D W hW
    have hminus := containerType_minus K V c CPlus CMinus D W' hW'
    exact D.disjoint (c p) ⟨hplus p hpW, hminus p hpW'⟩
  · have hminus := containerType_minus K V c CPlus CMinus D W hW
    have hplus := containerType_plus K V c CPlus CMinus D W' hW'
    exact D.disjoint (c p) ⟨hplus p hpW', hminus p hpW⟩
  · exact hne (hW.trans hW'.symm)

/-- Adjacent `k`-subspaces have a common projective point as soon as `k ≥ 2`.
Their intersection has dimension `k-1`, hence positive dimension. -/
theorem adjacentContainers_commonPoint {k : ℕ} (hk : 2 ≤ k)
    {W W' : Grassmannian K V k}
    (hWW' : GrassmannGraph.Adjacent K V W W') :
    ∃ p : Point K V,
      memSubspace K V p W.1 ∧ memSubspace K V p W'.1 := by
  have hinter : Module.finrank K
      (W.1 ⊓ W'.1 : Submodule K V) = k - 1 := by
    have h := hWW'.2
    omega
  let I : Grassmannian K V (k - 1) :=
    ⟨W.1 ⊓ W'.1, hinter⟩
  obtain ⟨p, hp⟩ :=
    GrassmannGraph.everySubspaceHasPoint_of_pos K V (by omega) I
  exact ⟨p, hp.trans inf_le_left, hp.trans inf_le_right⟩

/-- The chosen type is invariant across every Grassmann-graph edge. -/
theorem containerType_eq_of_adjacent {k : ℕ} (hk : 2 ≤ k)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := k))
    {W W' : Grassmannian K V k}
    (hWW' : GrassmannGraph.Adjacent K V W W') :
    containerType K V c CPlus CMinus D W =
      containerType K V c CPlus CMinus D W' := by
  obtain ⟨p, hpW, hpW'⟩ := adjacentContainers_commonPoint K V hk hWW'
  exact containerType_eq_of_commonPoint K V c CPlus CMinus D hpW hpW'

/-- Connectivity propagates the local dichotomy to all ambient projective
points.  This is the complete geometric reduction: only
`TwoClassContainerData.container_uniform` remains to be supplied by the
coefficient arithmetic/classification on one container. -/
theorem all_points_plus_or_all_points_minus {k : ℕ}
    [FiniteDimensional K V]
    (hk : 2 ≤ k) (hkV : k ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := k)) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) := by
  obtain ⟨S, hS⟩ :=
    GrassmannGraph.hasAllSubspaceDimensions_finiteDimensional K V k hkV
  let W₀ : Grassmannian K V k := ⟨S, hS⟩
  have huniform : ∀ W : Grassmannian K V k,
      containerType K V c CPlus CMinus D W =
        containerType K V c CPlus CMinus D W₀ := by
    intro W
    exact GrassmannGraph.localInvariant_constant_finiteDimensional
      K V hkV (containerType K V c CPlus CMinus D)
      (fun _ _ h ↦ containerType_eq_of_adjacent K V hk c CPlus CMinus D h)
      W W₀
  cases htype : containerType K V c CPlus CMinus D W₀
  · left
    intro p
    obtain ⟨W, hpW, _⟩ :=
      GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension K V
        (GrassmannGraph.hasSubspaceExtension_finiteDimensional K V)
        hk hkV p p
    have hWtype : containerType K V c CPlus CMinus D W = .plus :=
      (huniform W).trans htype
    exact (containerType_plus K V c CPlus CMinus D W hWtype) p hpW
  · right
    intro p
    obtain ⟨W, hpW, _⟩ :=
      GrassmannGraph.hasPairPointExtension_of_hasSubspaceExtension K V
        (GrassmannGraph.hasSubspaceExtension_finiteDimensional K V)
        hk hkV p p
    have hWtype : containerType K V c CPlus CMinus D W = .minus :=
      (huniform W).trans htype
    exact (containerType_minus K V c CPlus CMinus D W hWtype) p hpW

/-- Projective-line specialization of the geometric propagation theorem. -/
theorem all_points_plus_or_all_points_minus_of_lines
    [FiniteDimensional K V]
    (hV : 2 ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := 2)) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) :=
  all_points_plus_or_all_points_minus K V (k := 2)
    (by omega) hV c CPlus CMinus D

/-- Projective-plane specialization of the geometric propagation theorem. -/
theorem all_points_plus_or_all_points_minus_of_planes
    [FiniteDimensional K V]
    (hV : 3 ≤ Module.finrank K V)
    (c : Point K V → A) (CPlus CMinus : A → Prop)
    (D : TwoClassContainerData K V c CPlus CMinus (k := 3)) :
    (∀ p : Point K V, CPlus (c p)) ∨
      ∀ p : Point K V, CMinus (c p) :=
  all_points_plus_or_all_points_minus K V (k := 3)
    (by omega) hV c CPlus CMinus D

end GeometricTypePropagation

end GrassmannDegreeOne
