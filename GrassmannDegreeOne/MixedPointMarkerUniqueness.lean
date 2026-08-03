import GrassmannDegreeOne.PurePointMarkerSamePolarity
import GrassmannDegreeOne.CovectorIndicatorInjectivity
import GrassmannDegreeOne.PointOmitEscapeBasisExchange

/-!
# Recovering the point parameter of mixed forms

The existing incidence API does not yet combine all three conditions needed
by the mixed/mixed comparison.  `PointOmitEscapeRealization` isolates that
single geometric primitive.  Conditional on it, equal evaluations recover
the point parameter, hence the canonical signed point marker, without any
covector-parameter uniqueness.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

/-- A test subspace can contain `p`, omit a distinct `q`, and escape a
hyperplane which does not contain `q`. -/
def PointOmitEscapeRealization
    (M : Type*) [AddCommGroup M] [Module K M] (k : ℕ) : Prop :=
  ∀ (p q : Point K M) (r : Covector K M),
    p ≠ q → ¬Incident K M q r →
      ∃ W : Grassmannian K M k,
        memSubspace K M p W.1 ∧
          ¬memSubspace K M q W.1 ∧
          ¬W.1 ≤ r.submodule.dualCoannihilator

/-- The three-condition realization is automatic when the point required to
lie in the test subspace is itself outside the hyperplane. -/
theorem exists_point_omit_escape_of_nonincident
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r : Covector K M)
    (hpq : p ≠ q) (hpr : ¬Incident K M p r)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M) :
    ∃ W : Grassmannian K M k,
      memSubspace K M p W.1 ∧
        ¬memSubspace K M q W.1 ∧
        ¬W.1 ≤ r.submodule.dualCoannihilator := by
  obtain ⟨W, hpW, hqW⟩ :=
    exists_grassmannian_containing_point_omitting_point
      K p q hpq h1k hkM
  exact ⟨W, hpW, hqW, fun hWr => hpr (hpW.trans hWr)⟩

/-- The basis exchange discharges the three-condition realization throughout
the target range. -/
theorem pointOmitEscapeRealization_finiteDimensional
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (h2k : 2 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M) :
    PointOmitEscapeRealization K M k := by
  intro p q r hpq hqr
  by_cases hpr : Incident K M p r
  · exact exists_grassmannian_point_mem_point_not_mem_not_le_kernel
      K p q r hpq hpr hqr h2k hkM
  · exact exists_point_omit_escape_of_nonincident
      K p q r hpq hpr (by omega) hkM

/-- Mixed point recovery is unconditional whenever at least one cross
incidence is absent.  Thus the only geometric residual is the case
`p ∈ ker s` and `q ∈ ker r` simultaneously. -/
theorem point_eq_of_pointHyperplane_evaluationsEqual_of_cross_nonincident
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (hcross : ¬Incident K M p s ∨ ¬Incident K M q r)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k)
      (.pointHyperplane q s hqs)) :
    p = q := by
  by_contra hpq
  rcases hcross with hps | hqr
  · obtain ⟨W, hpW, hqW, hWs⟩ :=
      exists_point_omit_escape_of_nonincident K p q s hpq hps h1k hkM
    have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
      fun h => hpr (hpW.trans h)
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hqW, hWr, hWs] at h
  · have hqp : q ≠ p := Ne.symm hpq
    obtain ⟨W, hqW, hpW, hWr⟩ :=
      exists_point_omit_escape_of_nonincident K q p r hqp hqr h1k hkM
    have hWs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
      fun h => hqs (hqW.trans h)
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hqW, hWr, hWs] at h

/-- Equal evaluations of two negative mixed forms recover their point
parameter.  The covectors need not yet be identified. -/
theorem point_eq_of_pointHyperplane_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M]
    {k : ℕ} (hrealize : PointOmitEscapeRealization K M k)
    (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k)
      (.pointHyperplane q s hqs)) :
    p = q := by
  by_contra hpq
  obtain ⟨W, hpW, hqW, hWs⟩ := hrealize p q s hpq hqs
  have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
    fun h => hpr (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hqW, hWr, hWs] at h

/-- Therefore equal negative mixed forms have the same canonical positive
point marker, independently of covector recovery. -/
theorem canonicalPointMarker_eq_of_pointHyperplane_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M]
    {k : ℕ} (hrealize : PointOmitEscapeRealization K M k)
    (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k)
      (.pointHyperplane q s hqs)) :
    TrivialForm.canonicalPointMarker K M
        (.pointHyperplane p r hpr : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M
        (.pointHyperplane q s hqs : TrivialForm K M k) := by
  have hpq : p = q := point_eq_of_pointHyperplane_evaluationsEqual K
    hrealize p q r s hpr hqs heval
  subst q
  rfl

/-- Complemented mixed forms recover the same point parameter by the identical
incidence test. -/
theorem point_eq_of_pointHyperplaneComplement_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M]
    {k : ℕ} (hrealize : PointOmitEscapeRealization K M k)
    (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.pointHyperplaneComplement q s hqs)) :
    p = q := by
  by_contra hpq
  obtain ⟨W, hpW, hqW, hWs⟩ := hrealize p q s hpq hqs
  have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
    fun h => hpr (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hqW, hWr, hWs] at h

/-- The same cross-nonincidence reduction for complemented mixed forms. -/
theorem point_eq_of_pointHyperplaneComplement_evaluationsEqual_of_cross_nonincident
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (hcross : ¬Incident K M p s ∨ ¬Incident K M q r)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.pointHyperplaneComplement q s hqs)) :
    p = q := by
  by_contra hpq
  rcases hcross with hps | hqr
  · obtain ⟨W, hpW, hqW, hWs⟩ :=
      exists_point_omit_escape_of_nonincident K p q s hpq hps h1k hkM
    have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
      fun h => hpr (hpW.trans h)
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hqW, hWr, hWs] at h
  · have hqp : q ≠ p := Ne.symm hpq
    obtain ⟨W, hqW, hpW, hWr⟩ :=
      exists_point_omit_escape_of_nonincident K q p r hqp hqr h1k hkM
    have hWs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
      fun h => hqs (hqW.trans h)
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hqW, hWr, hWs] at h

/-- Thus equal positive mixed forms have the same canonical negative point
marker before their covectors have been recovered. -/
theorem canonicalPointMarker_eq_of_pointHyperplaneComplement_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M]
    {k : ℕ} (hrealize : PointOmitEscapeRealization K M k)
    (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.pointHyperplaneComplement q s hqs)) :
    TrivialForm.canonicalPointMarker K M
        (.pointHyperplaneComplement p r hpr : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M
        (.pointHyperplaneComplement q s hqs : TrivialForm K M k) := by
  have hpq : p = q :=
    point_eq_of_pointHyperplaneComplement_evaluationsEqual K
      hrealize p q r s hpr hqs heval
  subst q
  rfl

/-- Once the point parameters of two negative mixed forms agree, cancellation
and hyperplane-indicator injectivity recover the covector parameter. -/
theorem covector_eq_of_pointHyperplane_evaluationsEqual_of_point_eq
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (hpq : p = q) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k)
      (.pointHyperplane q s hqs)) :
    r = s := by
  subst q
  apply covector_eq_of_hyperplaneIndicator_eq K r s h1k hkM
  intro W
  have h := heval W
  simp only [TrivialForm.eval] at h
  linarith

/-- The identical cancellation recovers covectors for positive complemented
mixed forms. -/
theorem covector_eq_of_pointHyperplaneComplement_evaluationsEqual_of_point_eq
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (hpq : p = q) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.pointHyperplaneComplement q s hqs)) :
    r = s := by
  subst q
  apply covector_eq_of_hyperplaneIndicator_eq K r s h1k hkM
  intro W
  have h := heval W
  simp only [TrivialForm.eval] at h
  linarith

/-- In the target range, equal negative mixed forms recover both projective
parameters. -/
theorem point_and_covector_eq_of_pointHyperplane_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k)
      (.pointHyperplane q s hqs)) :
    p = q ∧ r = s := by
  have hrealize : PointOmitEscapeRealization K M k :=
    pointOmitEscapeRealization_finiteDimensional K h2k hkM
  have hpq : p = q := point_eq_of_pointHyperplane_evaluationsEqual K hrealize
    p q r s hpr hqs heval
  exact ⟨hpq,
    covector_eq_of_pointHyperplane_evaluationsEqual_of_point_eq K
      p q r s hpr hqs hpq (by omega) hkM heval⟩

/-- In the target range, equal positive complemented mixed forms recover both
projective parameters. -/
theorem point_and_covector_eq_of_pointHyperplaneComplement_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (hqs : ¬Incident K M q s)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.pointHyperplaneComplement q s hqs)) :
    p = q ∧ r = s := by
  have hrealize : PointOmitEscapeRealization K M k :=
    pointOmitEscapeRealization_finiteDimensional K h2k hkM
  have hpq : p = q :=
    point_eq_of_pointHyperplaneComplement_evaluationsEqual K
    hrealize p q r s hpr hqs heval
  exact ⟨hpq,
    covector_eq_of_pointHyperplaneComplement_evaluationsEqual_of_point_eq K
      p q r s hpr hqs hpq (by omega) hkM heval⟩

end GrassmannDegreeOne
