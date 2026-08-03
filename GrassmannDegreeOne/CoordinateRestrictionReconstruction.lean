import GrassmannDegreeOne.GrassmannLinearEquivTransport
import GrassmannDegreeOne.MainReduction
import GrassmannDegreeOne.RestrictionMarkerCoherence

/-!
# From local restriction data to coordinate Step 3

Local DOT supplies a trivial form on every fixed-dimensional container.
Restriction tables and Grassmann connectivity show that these forms have one
polarity.  The remaining geometric step is to glue their canonical local
point or covector markers to one ambient trivial form.  This module isolates
that step as `AmbientMarkerGluingLaw` and proves that it implies the actual
coordinate DOT restriction statement.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uK uV

variable (K : Type uK) [Field K]
variable (V : Type uV) [AddCommGroup V] [Module K V]

/-- Package local DOT witnesses using the intrinsic markers of the chosen
local trivial forms. -/
noncomputable def coherentLocalClassification_of_localDOT
    {k n : ℕ} {f : Grassmannian K V k → ℝ}
    [Fintype (Point K V)]
    [∀ W : Grassmannian K V n, Fintype (Point K W.1)]
    (hDOT : ∀ W : Grassmannian K V n, IsDOT K W.1 k)
    (hbool : IsBoolean K V f) (hdegree : HasDegreeOne K V f) :
    CoherentLocalClassification (n := n) K V f where
  trivialization W := by
    let htrivial := Restriction.isTrivial_restrict_of_isDOT
      W.1 (hDOT W) hbool hdegree
    exact
      { form := Classical.choose htrivial
        realizes := Classical.choose_spec htrivial }

/-- The sole ambient marker-gluing interface left after polarity propagation.

It asks that a coherent family whose local forms all have the same polarity
is obtained by restricting one ambient trivial form.  The conclusion is
exactly the hypothesis consumed by
`CoherentLocalClassification.isTrivial_of_ambientReconstruction`. -/
def AmbientMarkerGluingLaw (universeWitness : Type uV) : Prop :=
  ∀ (M : Type uV) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    ∀ {k n : ℕ} {f : Grassmannian K M k → ℝ}
      (data : CoherentLocalClassification (n := n) K M f),
      2 ≤ k → k + 2 ≤ n → n ≤ Module.finrank K M →
      (∃ s : RestrictionPolarity, ∀ W : Grassmannian K M n,
        data.toLocalClassification.localPolarity W = s) →
      ∃ t : TrivialForm K M k, ∀ W : Grassmannian K M n,
        Restriction.restrict W.1
            (TrivialForm.eval (𝔽 := K) (V := M) t) =
          TrivialForm.eval (𝔽 := K) (V := W.1)
            (data.trivialization W).form

/-- Local DOT on all containers implies ambient triviality once boundary
polarity uniqueness and marker gluing are supplied. -/
theorem isTrivial_of_localDOT_of_ambientMarkerGluing
    [FiniteDimensional K V] [Fintype (Point K V)]
    {k n : ℕ} {f : Grassmannian K V k → ℝ}
    [∀ W : Grassmannian K V n, Fintype (Point K W.1)]
    (hDOT : ∀ W : Grassmannian K V n, IsDOT K W.1 k)
    (hbool : IsBoolean K V f) (hdegree : HasDegreeOne K V f)
    (h2k : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hnV : n ≤ Module.finrank K V)
    (hboundary : TrivialForm.CodimensionOnePolarityUnique K V k)
    (hglue : AmbientMarkerGluingLaw K V) :
    IsTrivial K V f := by
  let data := coherentLocalClassification_of_localDOT K V
    hDOT hbool hdegree
  have huniform :
      ∃ s : RestrictionPolarity, ∀ W : Grassmannian K V n,
        data.toLocalClassification.localPolarity W = s :=
    RestrictionTable.exists_uniformPolarity_of_coherentLocalClassification
      data h2k hkn hnV hboundary
  obtain ⟨t, ht⟩ := hglue V data h2k hkn hnV huniform
  exact data.isTrivial_of_ambientReconstruction (by omega) hnV t ht

/-- In the stable range, ambient marker gluing is the only remaining input:
common-intersection polarity uniqueness is already unconditional. -/
theorem isTrivial_of_localDOT_of_ambientMarkerGluing_stable
    [FiniteDimensional K V] [Fintype (Point K V)]
    {k n : ℕ} {f : Grassmannian K V k → ℝ}
    [∀ W : Grassmannian K V n, Fintype (Point K W.1)]
    (hDOT : ∀ W : Grassmannian K V n, IsDOT K W.1 k)
    (hbool : IsBoolean K V f) (hdegree : HasDegreeOne K V f)
    (h2k : 2 ≤ k) (hkn : k + 3 ≤ n)
    (hnV : n ≤ Module.finrank K V)
    (hglue : AmbientMarkerGluingLaw K V) :
    IsTrivial K V f := by
  let data := coherentLocalClassification_of_localDOT K V
    hDOT hbool hdegree
  have hedge : data.toLocalClassification.EdgePolarityInvariant :=
    RestrictionTable.coordinateRestrictionStep3
      data.toLocalClassification h2k hkn
  have huniform :
      ∃ s : RestrictionPolarity, ∀ W : Grassmannian K V n,
        data.toLocalClassification.localPolarity W = s :=
    data.toLocalClassification.exists_uniformPolarity hedge hnV
  obtain ⟨t, ht⟩ := hglue V data h2k (by omega) hnV huniform
  exact data.isTrivial_of_ambientReconstruction (by omega) hnV t ht

/-- Boundary uniqueness in every coordinate universe.  Only `a = 2` in
restriction Step 3 uses this law; for `3 ≤ a` the existing stable
common-intersection theorem proves polarity uniqueness directly. -/
def CoordinateBoundaryPolarityLaw [Finite K] : Prop :=
  ∀ (n k : ℕ), 2 ≤ k →
    TrivialForm.CodimensionOnePolarityUnique K (Fin n → K) k

/-- Ambient marker gluing upgrades local coordinate DOT to the actual Step 3
implication.  The two remaining inputs are stated separately because they are
geometrically independent: a one-spare-dimension support count and canonical
ambient marker reconstruction. -/
theorem coordinateRestrictionStep3_of_markerGluing
    [Finite K]
    (hboundary : CoordinateBoundaryPolarityLaw K)
    (hglue : ∀ n : ℕ, AmbientMarkerGluingLaw K (Fin n → K)) :
    CoordinateRestrictionStep3 K := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  intro a b a' h2a h2b haa hsource
  let V' := Fin (a' + b) → K
  letI : FiniteDimensional K V' := by
    dsimp [V']
    infer_instance
  letI : Fintype (Point K V') := Fintype.ofFinite (Point K V')
  letI : Fintype (Point K (Fin (a + b) → K)) :=
    Fintype.ofFinite (Point K (Fin (a + b) → K))
  letI : ∀ W : Grassmannian K V' (a + b), Fintype (Point K W.1) :=
    fun _ => Fintype.ofFinite _
  have hsource' : IsDOT K (Fin (a + b) → K) b := by
    simpa [CoordinateDOT] using hsource
  have hlocalDOT : ∀ W : Grassmannian K V' (a + b), IsDOT K W.1 b := by
    intro W
    let e : W.1 ≃ₗ[K] (Fin (a + b) → K) :=
      LinearEquiv.ofFinrankEq W.1 (Fin (a + b) → K) (by
        rw [W.2, Module.finrank_fin_fun])
    exact (LinearEquivTransport.isDOT_iff K e b).mpr hsource'
  have hnV : a + b ≤ Module.finrank K V' := by
    rw [show Module.finrank K V' = a' + b by
      simpa [V'] using (Module.finrank_fin_fun K (n := a' + b))]
    omega
  have htarget : IsDOT K V' b := by
    intro f hbool hdegree
    exact isTrivial_of_localDOT_of_ambientMarkerGluing K V'
      hlocalDOT hbool hdegree h2b (by omega) hnV
      (hboundary (a' + b) b h2b) (hglue (a' + b))
  simpa [CoordinateDOT, V'] using htarget

end GrassmannDegreeOne
