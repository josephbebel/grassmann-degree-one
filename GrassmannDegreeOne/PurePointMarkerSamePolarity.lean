import GrassmannDegreeOne.CanonicalPointMarkerUniqueness

/-!
# Pure point markers among all same-polarity forms

The two theorems below complete the constructor matrix when the known
presentation is a pure point or pure complemented-point form.  The cases in
which the known presentation is `pointHyperplane` or
`pointHyperplaneComplement` are deliberately not claimed here.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

theorem canonicalPointMarker_eq_of_point_and_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.point p : TrivialForm K M k) s)
    (hpol : TrivialForm.polarity K M
        (.point p : TrivialForm K M k) =
      TrivialForm.polarity K M s) :
    TrivialForm.canonicalPointMarker K M
        (.point p : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M s := by
  cases s with
  | zero =>
      obtain ⟨W, hpW⟩ :=
        TrivialForm.exists_grassmannian_containing_point K M (k := k) p
          (by omega) (by omega)
      have h := heval W
      simp [TrivialForm.eval, pointIndicator, hpW] at h
  | one => simp [TrivialForm.polarity] at hpol
  | point q =>
      exact canonicalPointMarker_eq_of_point_evaluationsEqual K p q
        (by omega) hkM heval
  | pointComplement q => simp [TrivialForm.polarity] at hpol
  | hyperplane r => simp [TrivialForm.polarity] at hpol
  | hyperplaneComplement r =>
      by_cases hpr : Incident K M p r
      · obtain ⟨W, hpW, hWr⟩ :=
          TrivialForm.exists_grassmannian_point_mem_le_covectorKernel
            K M p r hpr (by omega) hkM
        have h := heval W
        simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
          hpW, hWr] at h
      · obtain ⟨W, hpW, hWr⟩ :=
          TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
            K M p r (by omega) hkM
        have h := heval W
        simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
          hpW, hWr] at h
  | pointHyperplane q r hqr =>
      simp [TrivialForm.polarity] at hpol
  | pointHyperplaneComplement q r hqr =>
      obtain ⟨W, hpW, hqW⟩ :=
        TrivialForm.exists_grassmannian_containing_two_points
          K M p q h2k (by omega)
      have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
        fun h => hqr (hqW.trans h)
      have h := heval W
      simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
        hpW, hqW, hWr] at h

theorem canonicalPointMarker_eq_of_pointComplement_and_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p : Point K M) (s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointComplement p : TrivialForm K M k) s)
    (hpol : TrivialForm.polarity K M
        (.pointComplement p : TrivialForm K M k) =
      TrivialForm.polarity K M s) :
    TrivialForm.canonicalPointMarker K M
        (.pointComplement p : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M s := by
  cases s with
  | zero => simp [TrivialForm.polarity] at hpol
  | one =>
      obtain ⟨W, hpW⟩ :=
        TrivialForm.exists_grassmannian_containing_point K M (k := k) p
          (by omega) (by omega)
      have h := heval W
      simp [TrivialForm.eval, pointIndicator, hpW] at h
  | point q => simp [TrivialForm.polarity] at hpol
  | pointComplement q =>
      exact canonicalPointMarker_eq_of_pointComplement_evaluationsEqual
        K p q (by omega) hkM heval
  | hyperplane r =>
      by_cases hpr : Incident K M p r
      · obtain ⟨W, hpW, hWr⟩ :=
          TrivialForm.exists_grassmannian_point_mem_le_covectorKernel
            K M p r hpr (by omega) hkM
        have h := heval W
        simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
          hpW, hWr] at h
      · obtain ⟨W, hpW, hWr⟩ :=
          TrivialForm.exists_grassmannian_point_not_mem_not_le_covectorKernel
            K M p r (by omega) hkM
        have h := heval W
        simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
          hpW, hWr] at h
  | hyperplaneComplement r => simp [TrivialForm.polarity] at hpol
  | pointHyperplane q r hqr =>
      obtain ⟨W, hpW, hqW⟩ :=
        TrivialForm.exists_grassmannian_containing_two_points
          K M p q h2k (by omega)
      have hWr : ¬W.1 ≤ r.submodule.dualCoannihilator :=
        fun h => hqr (hqW.trans h)
      have h := heval W
      simp [TrivialForm.eval, pointIndicator, hyperplaneIndicator,
        hpW, hqW, hWr] at h
  | pointHyperplaneComplement q r hqr =>
      simp [TrivialForm.polarity] at hpol

end GrassmannDegreeOne
