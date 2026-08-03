import GrassmannDegreeOne.GrassmannConnectivity

/-! # Connectivity of Grassmannians containing a fixed subspace -/

namespace GrassmannDegreeOne

namespace GrassmannGraph

variable (K : Type*) [Field K]
variable (M : Type*) [AddCommGroup M] [Module K M]

/-- The `n`-subspaces containing a fixed subspace `A`. -/
def fixedSubspaceSet {n : ℕ} (A : Submodule K M) :
    Set (Grassmannian K M n) := {W | A ≤ W.1}

/-- The induced Grassmann graph on the `n`-subspaces containing `A`. -/
def fixedSubspaceGraph {n : ℕ} (A : Submodule K M) :
    SimpleGraph (fixedSubspaceSet K M (n := n) A) :=
  (graph K M n).induce (fixedSubspaceSet K M A)

/-- Quotient correspondence for subspaces containing an arbitrary fixed
`d`-subspace. -/
noncomputable def quotientFixedSubspaceEquiv [FiniteDimensional K M]
    {n d : ℕ} (A : Submodule K M) (hA : Module.finrank K A = d)
    (hdn : d ≤ n) :
    Grassmannian K (M ⧸ A) (n - d) ≃
      fixedSubspaceSet K M (n := n) A where
  toFun S := by
    let H := S.1.comap A.mkQ
    have hH : Module.finrank K H = n := by
      have hdim := quotientFinrankFormula K M A S.1
      rw [hA, S.2] at hdim
      exact hdim.trans (Nat.add_sub_of_le hdn)
    exact ⟨⟨H, hH⟩, Submodule.le_comap_mkQ _ _⟩
  invFun W := by
    let S := (Submodule.comapMkQRelIso A).symm ⟨W.1.1, W.2⟩
    have hS : Module.finrank K S = n - d := by
      have hdim := quotientFinrankFormula K M A S
      have hcomap : S.comap A.mkQ = W.1.1 :=
        congrArg Subtype.val
          ((Submodule.comapMkQRelIso A).apply_symm_apply ⟨W.1.1, W.2⟩)
      rw [hcomap, W.1.2, hA] at hdim
      omega
    exact ⟨S, hS⟩
  left_inv S := by
    apply Subtype.ext
    change (Submodule.comapMkQRelIso A).symm
      ((Submodule.comapMkQRelIso A) S.1) = S.1
    exact (Submodule.comapMkQRelIso A).symm_apply_apply S.1
  right_inv W := by
    apply Subtype.ext
    apply Subtype.ext
    change ((Submodule.comapMkQRelIso A)
      ((Submodule.comapMkQRelIso A).symm ⟨W.1.1, W.2⟩)).1 = W.1.1
    exact congrArg Subtype.val
      ((Submodule.comapMkQRelIso A).apply_symm_apply ⟨W.1.1, W.2⟩)

/-- The arbitrary fixed-subspace quotient correspondence preserves
Grassmann adjacency. -/
noncomputable def quotientFixedSubspaceGraphIso [FiniteDimensional K M]
    {n d : ℕ} (A : Submodule K M) (hA : Module.finrank K A = d)
    (hdn : d ≤ n) :
    graph K (M ⧸ A) (n - d) ≃g fixedSubspaceGraph K M (n := n) A where
  toEquiv := quotientFixedSubspaceEquiv K M A hA hdn
  map_rel_iff' := by
    intro S T
    change Adjacent K M _ _ ↔ Adjacent K (M ⧸ A) S T
    have hinj : Function.Injective
        (fun U => (quotientFixedSubspaceEquiv K M A hA hdn U).1) := by
      intro U U' hUU'
      apply (quotientFixedSubspaceEquiv K M A hA hdn).injective
      exact Subtype.ext hUU'
    have hne :
        ((quotientFixedSubspaceEquiv K M A hA hdn S).1 ≠
          (quotientFixedSubspaceEquiv K M A hA hdn T).1) ↔ S ≠ T :=
      hinj.ne_iff
    have hdim := quotientFinrankFormula K M A
      ((S.1) ⊓ (T.1) : Submodule K (M ⧸ A))
    rw [hA, Submodule.comap_inf] at hdim
    constructor
    · rintro ⟨hST, hinter⟩
      refine ⟨hne.mp hST, ?_⟩
      change Module.finrank K
        (S.1.comap A.mkQ ⊓ T.1.comap A.mkQ : Submodule K M) + 1 = n at hinter
      rw [hdim] at hinter
      change Module.finrank K
        ((S.1) ⊓ (T.1) : Submodule K (M ⧸ A)) + 1 = n - d
      omega
    · rintro ⟨hST, hinter⟩
      refine ⟨hne.mpr hST, ?_⟩
      change Module.finrank K
        ((S.1) ⊓ (T.1) : Submodule K (M ⧸ A)) + 1 = n - d at hinter
      change Module.finrank K
        (S.1.comap A.mkQ ⊓ T.1.comap A.mkQ : Submodule K M) + 1 = n
      rw [hdim]
      omega

/-- Every two `n`-containers containing `A` are connected through adjacent
containers still containing `A`. -/
theorem fixedSubspaceGraph_preconnected [FiniteDimensional K M]
    {n d : ℕ} (A : Submodule K M) (hA : Module.finrank K A = d)
    (hdn : d ≤ n) (hnM : n ≤ Module.finrank K M) :
    (fixedSubspaceGraph K M (n := n) A).Preconnected := by
  let e := quotientFixedSubspaceGraphIso K M A hA hdn
  apply e.preconnected_iff.mp
  exact graph_preconnected_finiteDimensional K (n - d) (M ⧸ A)
    (by
      have hle := Submodule.finrank_le A
      have hdim := A.finrank_quotient_add_finrank
      rw [hA] at hdim
      omega)

end GrassmannGraph

end GrassmannDegreeOne
