import GrassmannDegreeOne.AmbientMarkerGluing

/-! # Gluing compatible local functionals

Projective covectors cannot be propagated from an arbitrary ambient extension
of one local marker.  The sound linear endpoint is instead the following:
after representatives have been scaled to agree on overlaps, they glue to a
single ambient functional.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

namespace RestrictionTable

universe uM

variable {M : Type uM} [AddCommGroup M] [Module K M]

/-- Local linear representatives on all `n`-containers, with exact (rather
than merely projective) agreement wherever two containers overlap. -/
structure CompatibleLocalFunctionalFamily (n : ℕ) where
  functional : ∀ W : Grassmannian K M n, Module.Dual K W.1
  compatible : ∀ (W W' : Grassmannian K M n) (x : M)
      (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
    functional W ⟨x, hxW⟩ = functional W' ⟨x, hxW'⟩

namespace CompatibleLocalFunctionalFamily

variable [FiniteDimensional K M]

private theorem exists_container_containing
    {n : ℕ} (hnM : n ≤ Module.finrank K M)
    (N : Submodule K M) (hNn : Module.finrank K N ≤ n) :
    ∃ W : Grassmannian K M n, N ≤ W.1 := by
  obtain ⟨W, hNW, hW⟩ :=
    GrassmannGraph.hasSubspaceExtension_finiteDimensional K M
      N n hNn hnM
  exact ⟨⟨W, hW⟩, hNW⟩

/-- Exact agreement on adjacent overlaps already implies agreement on every
overlap: for a nonzero common vector, connect the two containers inside its
fixed-point Grassmann graph. -/
noncomputable def of_adjacentCompatible
    {n : ℕ} (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M)
    (g : ∀ W : Grassmannian K M n, Module.Dual K W.1)
    (hadj : ∀ ⦃W W' : Grassmannian K M n⦄,
      GrassmannGraph.Adjacent K M W W' →
        ∀ (x : M) (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
          g W ⟨x, hxW⟩ = g W' ⟨x, hxW'⟩) :
    CompatibleLocalFunctionalFamily K (M := M) n := by
  have hfixed := (markerPropagationGraphs_available K h2n hnM).1
  refine { functional := g, compatible := ?_ }
  intro W W' x hxW hxW'
  by_cases hx : x = 0
  · subst x
    change g W 0 = g W' 0
    rw [map_zero, map_zero]
  · let p : Point K M := Projectivization.mk K x hx
    have hpW : memSubspace K M p W.1 := by
      rw [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hxW
    have hpW' : memSubspace K M p W'.1 := by
      rw [memSubspace, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hxW'
    let WX : GrassmannGraph.fixedPointSet K M (k := n) p := ⟨W, hpW⟩
    let WY : GrassmannGraph.fixedPointSet K M (k := n) p := ⟨W', hpW'⟩
    let value : GrassmannGraph.fixedPointSet K M (k := n) p → K :=
      fun A => g A.1 ⟨x, by
        exact A.2 (by
          rw [Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self x)⟩
    exact GrassmannGraph.localInvariant_constant_on_fixedPoint K M
      hfixed p value (by
        intro A B hAB
        exact hadj hAB x _ _) WX WY

/-- A compatible family of actual functional representatives glues to one
ambient functional.  The hypothesis `2 ≤ n` is used only to place two
vectors in a common container when checking additivity. -/
theorem exists_ambientFunctional
    {n : ℕ} (F : CompatibleLocalFunctionalFamily K (M := M) n)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M) :
    ∃ φ : Module.Dual K M,
      ∀ W : Grassmannian K M n, W.1.subtype.dualMap φ = F.functional W := by
  classical
  have hone : 1 ≤ n := by omega
  have hsingle (x : M) : Module.finrank K (K ∙ x) ≤ n := by
    have hle : Module.finrank K (K ∙ x) ≤ 1 := by
      simpa using (finrank_span_le_card ({x} : Set M) (R := K))
    exact hle.trans hone
  choose C hC using fun x : M =>
    exists_container_containing K hnM (K ∙ x) (hsingle x)
  have hxC (x : M) : x ∈ (C x).1 :=
    hC x (Submodule.mem_span_singleton_self x)
  let φ : Module.Dual K M :=
    { toFun := fun x => F.functional (C x) ⟨x, hxC x⟩
      map_add' := by
        intro x y
        let N : Submodule K M := (K ∙ x) ⊔ (K ∙ y)
        have hNn : Module.finrank K N ≤ n := by
          calc
            Module.finrank K N ≤
                Module.finrank K (K ∙ x) + Module.finrank K (K ∙ y) :=
              Submodule.finrank_add_le_finrank_add_finrank _ _
            _ ≤ 2 := by
              have hx := hsingle x
              have hy := hsingle y
              have hx' : Module.finrank K (K ∙ x) ≤ 1 := by
                simpa using (finrank_span_le_card ({x} : Set M) (R := K))
              have hy' : Module.finrank K (K ∙ y) ≤ 1 := by
                simpa using (finrank_span_le_card ({y} : Set M) (R := K))
              omega
            _ ≤ n := h2n
        obtain ⟨U, hNU⟩ := exists_container_containing K hnM N hNn
        have hxU : x ∈ U.1 := hNU
          (show x ∈ N from
            (show K ∙ x ≤ N from le_sup_left)
              (Submodule.mem_span_singleton_self x))
        have hyU : y ∈ U.1 := hNU
          (show y ∈ N from
            (show K ∙ y ≤ N from le_sup_right)
              (Submodule.mem_span_singleton_self y))
        have hxyU : x + y ∈ U.1 := U.1.add_mem hxU hyU
        calc
          F.functional (C (x + y)) ⟨x + y, hxC (x + y)⟩ =
              F.functional U ⟨x + y, hxyU⟩ :=
            F.compatible (C (x + y)) U (x + y) _ _
          _ = F.functional U ⟨x, hxU⟩ + F.functional U ⟨y, hyU⟩ := by
            change F.functional U (⟨x, hxU⟩ + ⟨y, hyU⟩) = _
            exact map_add (F.functional U) _ _
          _ = F.functional (C x) ⟨x, hxC x⟩ +
              F.functional (C y) ⟨y, hxC y⟩ := by
            rw [F.compatible (C x) U x _ _,
              F.compatible (C y) U y _ _]
      map_smul' := by
        intro a x
        have haxC : a • x ∈ (C x).1 := (C x).1.smul_mem a (hxC x)
        calc
          F.functional (C (a • x)) ⟨a • x, hxC (a • x)⟩ =
              F.functional (C x) ⟨a • x, haxC⟩ :=
            F.compatible (C (a • x)) (C x) (a • x) _ _
          _ = a • F.functional (C x) ⟨x, hxC x⟩ := by
            change F.functional (C x) (a • ⟨x, hxC x⟩) = _
            exact map_smul (F.functional (C x)) a _
    }
  refine ⟨φ, fun W => ?_⟩
  ext x
  change F.functional (C (x : M)) ⟨(x : M), hxC (x : M)⟩ = F.functional W x
  exact F.compatible (C (x : M)) W (x : M) _ x.2

end CompatibleLocalFunctionalFamily

/-- Projective local covectors together with a normalization whose scaled
representatives agree exactly on overlaps.  This scale datum is the cocycle
obligation hidden by pairwise equality of projective restrictions. -/
structure ScaledCompatibleLocalCovectorFamily (n : ℕ) where
  covector : ∀ W : Grassmannian K M n, Covector K W.1
  scale : Grassmannian K M n → Kˣ
  compatible : ∀ (W W' : Grassmannian K M n) (x : M)
      (hxW : x ∈ W.1) (hxW' : x ∈ W'.1),
    (scale W : K) • (covector W).rep ⟨x, hxW⟩ =
      (scale W' : K) • (covector W').rep ⟨x, hxW'⟩

namespace ScaledCompatibleLocalCovectorFamily

variable [FiniteDimensional K M]

/-- A coherently scaled projective family is the family of canonical
restrictions of one ambient projective covector. -/
theorem exists_ambientCovector
    {n : ℕ} (F : ScaledCompatibleLocalCovectorFamily K (M := M) n)
    (h2n : 2 ≤ n) (hnM : n ≤ Module.finrank K M) :
    ∃ r : Covector K M,
      ∀ W : Grassmannian K M n,
        ∃ hr : W.1.subtype.dualMap r.rep ≠ 0,
          RestrictionTable.restrictedCovector K M W.1 r hr = F.covector W := by
  let L : CompatibleLocalFunctionalFamily K (M := M) n :=
    { functional := fun W => (F.scale W : K) • (F.covector W).rep
      compatible := F.compatible }
  obtain ⟨φ, hφ⟩ :=
    CompatibleLocalFunctionalFamily.exists_ambientFunctional K L h2n hnM
  have hφne : φ ≠ 0 := by
    intro hzero
    obtain ⟨U, -, hUdim⟩ :=
      GrassmannGraph.hasSubspaceExtension_finiteDimensional K M
        (⊥ : Submodule K M) n (by simp) hnM
    let W : Grassmannian K M n := ⟨U, hUdim⟩
    have hz := hφ W
    rw [hzero, LinearMap.map_zero] at hz
    have hscaled : (F.scale W : K) • (F.covector W).rep = 0 := hz.symm
    exact (F.covector W).rep_nonzero
      ((smul_eq_zero.mp hscaled).resolve_left (F.scale W).ne_zero)
  let r : Covector K M := Projectivization.mk K φ hφne
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K φ hφne
  have ha' : (a : K) • φ = r.rep := by
    simpa only [r, Units.smul_def] using ha
  refine ⟨r, fun W => ?_⟩
  have hrestrict : W.1.subtype.dualMap r.rep =
      ((a : K) * (F.scale W : K)) • (F.covector W).rep := by
    calc
      W.1.subtype.dualMap r.rep =
          W.1.subtype.dualMap ((a : K) • φ) := by rw [ha']
      _ = (a : K) • W.1.subtype.dualMap φ := by rw [LinearMap.map_smul]
      _ = (a : K) • ((F.scale W : K) • (F.covector W).rep) := by
        rw [hφ W]
      _ = ((a : K) * (F.scale W : K)) • (F.covector W).rep := by
        rw [mul_smul]
  have hr : W.1.subtype.dualMap r.rep ≠ 0 := by
    rw [hrestrict]
    exact smul_ne_zero
      (mul_ne_zero a.ne_zero (F.scale W).ne_zero)
      (F.covector W).rep_nonzero
  refine ⟨hr, ?_⟩
  unfold RestrictionTable.restrictedCovector
  rw [← (F.covector W).mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  exact ⟨((a : K) * (F.scale W : K)), hrestrict.symm⟩

end ScaledCompatibleLocalCovectorFamily

end RestrictionTable

end GrassmannDegreeOne
