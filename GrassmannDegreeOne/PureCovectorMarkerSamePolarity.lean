import GrassmannDegreeOne.MixedPointMarkerUniqueness

/-! # Pure covector markers among all same-polarity forms -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

private theorem hyperplane_not_evaluationsEqual_one
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (h1k : 1 ≤ k)
    (hkM : k ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplane r : TrivialForm K M k) .one := by
  intro heval
  obtain ⟨W, hWr⟩ :=
    TrivialForm.exists_grassmannian_not_le_covectorKernel
      K M r h1k hkM
  have h := heval W
  simp [TrivialForm.eval, hyperplaneIndicator, hWr] at h

private theorem hyperplane_not_evaluationsEqual_pointComplement
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (p : Point K M)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplane r : TrivialForm K M k) (.pointComplement p) := by
  intro heval
  by_cases hpr : Incident K M p r
  · obtain ⟨W, hpW, hWr⟩ :=
      TrivialForm.exists_grassmannian_point_mem_le_covectorKernel
        K M p r hpr h1k hkM
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hWr] at h
  · obtain ⟨W, hpW, hWr⟩ :=
      TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
        K M p r h1k hkM
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hWr] at h

private theorem hyperplane_not_evaluationsEqual_pointHyperplane
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (p : Point K M) (s : Covector K M)
    (hps : ¬Incident K M p s) (h2k : 2 ≤ k)
    (hkM : k ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplane r : TrivialForm K M k) (.pointHyperplane p s hps) := by
  intro heval
  obtain ⟨W, hpW, hWr⟩ :=
    TrivialForm.exists_grassmannian_point_mem_not_le_covectorKernel
      K M p r h2k hkM
  have hWs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
    fun h => hps (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr, hWs] at h

private theorem hyperplaneComplement_not_evaluationsEqual_zero
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (h1k : 1 ≤ k)
    (hkM : k ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplaneComplement r : TrivialForm K M k) .zero := by
  intro heval
  obtain ⟨W, hWr⟩ :=
    TrivialForm.exists_grassmannian_not_le_covectorKernel
      K M r h1k hkM
  have h := heval W
  simp [TrivialForm.eval, hyperplaneIndicator, hWr] at h

private theorem hyperplaneComplement_not_evaluationsEqual_point
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (p : Point K M)
    (h1k : 1 ≤ k) (hkM : k + 1 ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplaneComplement r : TrivialForm K M k) (.point p) := by
  intro heval
  by_cases hpr : Incident K M p r
  · obtain ⟨W, hpW, hWr⟩ :=
      TrivialForm.exists_grassmannian_point_mem_le_covectorKernel
        K M p r hpr h1k hkM
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hWr] at h
  · obtain ⟨W, hpW, hWr⟩ :=
      TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
        K M p r h1k hkM
    have h := heval W
    simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
      hpW, hWr] at h

private theorem hyperplaneComplement_not_evaluationsEqual_pointHyperplaneComplement
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (p : Point K M) (s : Covector K M)
    (hps : ¬Incident K M p s) (h2k : 2 ≤ k)
    (hkM : k ≤ Module.finrank K M) :
    ¬TrivialForm.EvaluationsEqual K M
      (.hyperplaneComplement r : TrivialForm K M k)
      (.pointHyperplaneComplement p s hps) := by
  intro heval
  obtain ⟨W, hpW, hWr⟩ :=
    TrivialForm.exists_grassmannian_point_mem_not_le_covectorKernel
      K M p r h2k hkM
  have hWs : ¬W.1 ≤ s.submodule.dualCoannihilator :=
    fun h => hps (hpW.trans h)
  have h := heval W
  simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
    hpW, hWr, hWs] at h

theorem canonicalCovectorMarker_eq_of_hyperplane_and_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (t : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.hyperplane r : TrivialForm K M k) t)
    (hpol : TrivialForm.polarity K M
        (.hyperplane r : TrivialForm K M k) =
      TrivialForm.polarity K M t) :
    TrivialForm.canonicalCovectorMarker K M
        (.hyperplane r : TrivialForm K M k) =
      TrivialForm.canonicalCovectorMarker K M t := by
  cases t with
  | zero => simp [TrivialForm.polarity] at hpol
  | one => exact (hyperplane_not_evaluationsEqual_one
      K r (by omega) (by omega) heval).elim
  | point p => simp [TrivialForm.polarity] at hpol
  | pointComplement p => exact
      (hyperplane_not_evaluationsEqual_pointComplement
        K r p (by omega) hkM heval).elim
  | hyperplane s =>
      have hrs := covector_eq_of_hyperplaneIndicator_eq K r s
        (by omega) hkM (fun W => by simpa [TrivialForm.eval] using heval W)
      subst s
      rfl
  | hyperplaneComplement s => simp [TrivialForm.polarity] at hpol
  | pointHyperplane p s hps => exact
      (hyperplane_not_evaluationsEqual_pointHyperplane
        K r p s hps h2k (by omega) heval).elim
  | pointHyperplaneComplement p s hps =>
      simp [TrivialForm.polarity] at hpol

theorem canonicalCovectorMarker_eq_of_hyperplaneComplement_and_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (r : Covector K M) (t : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.hyperplaneComplement r : TrivialForm K M k) t)
    (hpol : TrivialForm.polarity K M
        (.hyperplaneComplement r : TrivialForm K M k) =
      TrivialForm.polarity K M t) :
    TrivialForm.canonicalCovectorMarker K M
        (.hyperplaneComplement r : TrivialForm K M k) =
      TrivialForm.canonicalCovectorMarker K M t := by
  cases t with
  | zero => exact (hyperplaneComplement_not_evaluationsEqual_zero
      K r (by omega) (by omega) heval).elim
  | one => simp [TrivialForm.polarity] at hpol
  | point p => exact (hyperplaneComplement_not_evaluationsEqual_point
      K r p (by omega) hkM heval).elim
  | pointComplement p => simp [TrivialForm.polarity] at hpol
  | hyperplane s => simp [TrivialForm.polarity] at hpol
  | hyperplaneComplement s =>
      have hrs := covector_eq_of_hyperplaneIndicator_eq K r s
        (by omega) hkM (fun W => by
          have h := heval W
          simp only [TrivialForm.eval] at h
          linarith)
      subst s
      rfl
  | pointHyperplane p s hps => simp [TrivialForm.polarity] at hpol
  | pointHyperplaneComplement p s hps => exact
      (hyperplaneComplement_not_evaluationsEqual_pointHyperplaneComplement
        K r p s hps h2k (by omega) heval).elim

end GrassmannDegreeOne
