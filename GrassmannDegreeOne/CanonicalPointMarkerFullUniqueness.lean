import GrassmannDegreeOne.MixedPointMarkerUniqueness

/-!
# Full same-polarity uniqueness of canonical point markers

The pure-starting constructor rows and mixed/mixed parameter recovery combine
with four elementary separation tests to determine the canonical signed point
marker of every trivial presentation.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

private theorem pointHyperplane_not_evaluationsEqual_one
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (r : Covector K M)
    (hpr : ¬Incident K M p r) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k) .one := by
  intro heval
  obtain ⟨W, hpW, hWr⟩ :=
    TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
      K M p r h1k hkM
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr] at h

private theorem pointHyperplane_not_evaluationsEqual_hyperplane
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (h2k : 2 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.pointHyperplane p r hpr : TrivialForm K M k) (.hyperplane s) := by
  intro heval
  obtain ⟨W, hpW, hWs⟩ :=
    TrivialForm.exists_grassmannian_point_mem_not_le_covectorKernel
      K M p s h2k (by omega)
  have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
    fun h => hpr (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr, hWs] at h

private theorem pointHyperplaneComplement_not_evaluationsEqual_zero
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (r : Covector K M)
    (hpr : ¬Incident K M p r) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k) .zero := by
  intro heval
  obtain ⟨W, hpW, hWr⟩ :=
    TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
      K M p r h1k hkM
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr] at h

private theorem pointHyperplaneComplement_not_evaluationsEqual_hyperplaneComplement
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (r s : Covector K M)
    (hpr : ¬Incident K M p r) (h2k : 2 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.pointHyperplaneComplement p r hpr : TrivialForm K M k)
      (.hyperplaneComplement s) := by
  intro heval
  obtain ⟨W, hpW, hWs⟩ :=
    TrivialForm.exists_grassmannian_point_mem_not_le_covectorKernel
      K M p s h2k (by omega)
  have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
    fun h => hpr (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr, hWs] at h

/-- Equal-evaluation presentations of the same polarity have the same
canonical signed point marker. -/
theorem canonicalPointMarker_eq_of_evaluationsEqual_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (t s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M t s)
    (hpol : TrivialForm.polarity K M t =
      TrivialForm.polarity K M s) :
    TrivialForm.canonicalPointMarker K M t =
      TrivialForm.canonicalPointMarker K M s := by
  cases t with
  | zero =>
      cases s with
      | zero => rfl
      | one => simp [TrivialForm.polarity] at hpol
      | point q =>
          exact (canonicalPointMarker_eq_of_point_and_samePolarity
            K q .zero h2k hkM (fun W => (heval W).symm) hpol.symm).symm
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane r => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement r => rfl
      | pointHyperplane q r hqr => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q r hqr =>
          exact (pointHyperplaneComplement_not_evaluationsEqual_zero
            K q r hqr (by omega) hkM
              (fun W => (heval W).symm)).elim
  | one =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one => rfl
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q =>
          exact (canonicalPointMarker_eq_of_pointComplement_and_samePolarity
            K q .one h2k hkM (fun W => (heval W).symm) hpol.symm).symm
      | hyperplane r => rfl
      | hyperplaneComplement r => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q r hqr =>
          exact (pointHyperplane_not_evaluationsEqual_one
            K q r hqr (by omega) hkM
              (fun W => (heval W).symm)).elim
      | pointHyperplaneComplement q r hqr =>
          simp [TrivialForm.polarity] at hpol
  | point p =>
      exact canonicalPointMarker_eq_of_point_and_samePolarity
        K p s h2k hkM heval hpol
  | pointComplement p =>
      exact canonicalPointMarker_eq_of_pointComplement_and_samePolarity
        K p s h2k hkM heval hpol
  | hyperplane r =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one => rfl
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q =>
          exact (canonicalPointMarker_eq_of_pointComplement_and_samePolarity
            K q (.hyperplane r) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | hyperplane s => rfl
      | hyperplaneComplement s => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q s hqs =>
          exact (pointHyperplane_not_evaluationsEqual_hyperplane
            K q s r hqs h2k hkM
              (fun W => (heval W).symm)).elim
      | pointHyperplaneComplement q s hqs =>
          simp [TrivialForm.polarity] at hpol
  | hyperplaneComplement r =>
      cases s with
      | zero => rfl
      | one => simp [TrivialForm.polarity] at hpol
      | point q =>
          exact (canonicalPointMarker_eq_of_point_and_samePolarity
            K q (.hyperplaneComplement r) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane s => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement s => rfl
      | pointHyperplane q s hqs => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q s hqs =>
          exact
            (pointHyperplaneComplement_not_evaluationsEqual_hyperplaneComplement
              K q s r hqs h2k hkM
                (fun W => (heval W).symm)).elim
  | pointHyperplane p r hpr =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one =>
          exact (pointHyperplane_not_evaluationsEqual_one
            K p r hpr (by omega) hkM heval).elim
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q =>
          exact (canonicalPointMarker_eq_of_pointComplement_and_samePolarity
            K q (.pointHyperplane p r hpr) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | hyperplane s =>
          exact (pointHyperplane_not_evaluationsEqual_hyperplane
            K p r s hpr h2k hkM heval).elim
      | hyperplaneComplement s => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q s hqs =>
          exact canonicalPointMarker_eq_of_pointHyperplane_evaluationsEqual
            K (pointOmitEscapeRealization_finiteDimensional K h2k hkM)
              p q r s hpr hqs heval
      | pointHyperplaneComplement q s hqs =>
          simp [TrivialForm.polarity] at hpol
  | pointHyperplaneComplement p r hpr =>
      cases s with
      | zero =>
          exact (pointHyperplaneComplement_not_evaluationsEqual_zero
            K p r hpr (by omega) hkM heval).elim
      | one => simp [TrivialForm.polarity] at hpol
      | point q =>
          exact (canonicalPointMarker_eq_of_point_and_samePolarity
            K q (.pointHyperplaneComplement p r hpr) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane s => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement s =>
          exact
            (pointHyperplaneComplement_not_evaluationsEqual_hyperplaneComplement
              K p r s hpr h2k hkM heval).elim
      | pointHyperplane q s hqs => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q s hqs =>
          exact
            canonicalPointMarker_eq_of_pointHyperplaneComplement_evaluationsEqual
              K (pointOmitEscapeRealization_finiteDimensional K h2k hkM)
                p q r s hpr hqs heval

/-- Predicate form consumed by common-intersection marker propagation. -/
theorem canonicalPointMarker_some_iff_of_evaluationsEqual_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (t s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M t s)
    (hpol : TrivialForm.polarity K M t =
      TrivialForm.polarity K M s) (m : PointMarkerSign × Point K M) :
    TrivialForm.canonicalPointMarker K M t = some m ↔
      TrivialForm.canonicalPointMarker K M s = some m := by
  rw [canonicalPointMarker_eq_of_evaluationsEqual_samePolarity
    K t s h2k hkM heval hpol]

end GrassmannDegreeOne
