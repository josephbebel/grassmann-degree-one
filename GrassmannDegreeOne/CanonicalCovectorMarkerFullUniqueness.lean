import GrassmannDegreeOne.CanonicalPointMarkerFullUniqueness
import GrassmannDegreeOne.PureCovectorMarkerSamePolarity

/-! # Full same-polarity uniqueness of canonical covector markers -/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

private theorem false_of_pointMarkers_ne
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (t s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M t s)
    (hpol : TrivialForm.polarity K M t = TrivialForm.polarity K M s)
    (hne : TrivialForm.canonicalPointMarker K M t ≠
      TrivialForm.canonicalPointMarker K M s) : False :=
  hne (canonicalPointMarker_eq_of_evaluationsEqual_samePolarity
    K t s h2k hkM heval hpol)

theorem canonicalCovectorMarker_eq_of_evaluationsEqual_samePolarity
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (t s : TrivialForm K M k)
    (h2k : 2 ≤ k) (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M t s)
    (hpol : TrivialForm.polarity K M t = TrivialForm.polarity K M s) :
    TrivialForm.canonicalCovectorMarker K M t =
      TrivialForm.canonicalCovectorMarker K M s := by
  cases t with
  | zero =>
      cases s with
      | zero => rfl
      | one => simp [TrivialForm.polarity] at hpol
      | point q => rfl
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane r => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement r =>
          exact (canonicalCovectorMarker_eq_of_hyperplaneComplement_and_samePolarity
            K r .zero h2k hkM (fun W => (heval W).symm) hpol.symm).symm
      | pointHyperplane q r hqr => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q r hqr =>
          exact False.elim (false_of_pointMarkers_ne K .zero
            (.pointHyperplaneComplement q r hqr) h2k hkM heval hpol (by
              simp [TrivialForm.canonicalPointMarker]))
  | one =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one => rfl
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q => rfl
      | hyperplane r =>
          exact (canonicalCovectorMarker_eq_of_hyperplane_and_samePolarity
            K r .one h2k hkM (fun W => (heval W).symm) hpol.symm).symm
      | hyperplaneComplement r => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q r hqr =>
          exact False.elim (false_of_pointMarkers_ne K .one
            (.pointHyperplane q r hqr) h2k hkM heval hpol (by
              simp [TrivialForm.canonicalPointMarker]))
      | pointHyperplaneComplement q r hqr =>
          simp [TrivialForm.polarity] at hpol
  | point p =>
      cases s with
      | zero => rfl
      | one => simp [TrivialForm.polarity] at hpol
      | point q => rfl
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane r => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement r =>
          exact (canonicalCovectorMarker_eq_of_hyperplaneComplement_and_samePolarity
            K r (.point p) h2k hkM (fun W => (heval W).symm) hpol.symm).symm
      | pointHyperplane q r hqr => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q r hqr =>
          exact False.elim (false_of_pointMarkers_ne K (.point p)
            (.pointHyperplaneComplement q r hqr) h2k hkM heval hpol (by
              simp [TrivialForm.canonicalPointMarker]))
  | pointComplement p =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one => rfl
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q => rfl
      | hyperplane r =>
          exact (canonicalCovectorMarker_eq_of_hyperplane_and_samePolarity
            K r (.pointComplement p) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | hyperplaneComplement r => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q r hqr =>
          exact False.elim (false_of_pointMarkers_ne K (.pointComplement p)
            (.pointHyperplane q r hqr) h2k hkM heval hpol (by
              simp [TrivialForm.canonicalPointMarker]))
      | pointHyperplaneComplement q r hqr =>
          simp [TrivialForm.polarity] at hpol
  | hyperplane r =>
      exact canonicalCovectorMarker_eq_of_hyperplane_and_samePolarity
        K r s h2k hkM heval hpol
  | hyperplaneComplement r =>
      exact canonicalCovectorMarker_eq_of_hyperplaneComplement_and_samePolarity
        K r s h2k hkM heval hpol
  | pointHyperplane p r hpr =>
      cases s with
      | zero => simp [TrivialForm.polarity] at hpol
      | one => exact False.elim (false_of_pointMarkers_ne K
          (.pointHyperplane p r hpr) .one h2k hkM heval hpol (by
            simp [TrivialForm.canonicalPointMarker]))
      | point q => simp [TrivialForm.polarity] at hpol
      | pointComplement q => exact False.elim (false_of_pointMarkers_ne K
          (.pointHyperplane p r hpr) (.pointComplement q)
            h2k hkM heval hpol (by simp [TrivialForm.canonicalPointMarker]))
      | hyperplane s =>
          exact (canonicalCovectorMarker_eq_of_hyperplane_and_samePolarity
            K s (.pointHyperplane p r hpr) h2k hkM
              (fun W => (heval W).symm) hpol.symm).symm
      | hyperplaneComplement s => simp [TrivialForm.polarity] at hpol
      | pointHyperplane q s hqs =>
          have hrs := (point_and_covector_eq_of_pointHyperplane_evaluationsEqual
            K p q r s hpr hqs h2k hkM heval).2
          subst s
          rfl
      | pointHyperplaneComplement q s hqs =>
          simp [TrivialForm.polarity] at hpol
  | pointHyperplaneComplement p r hpr =>
      cases s with
      | zero => exact False.elim (false_of_pointMarkers_ne K
          (.pointHyperplaneComplement p r hpr) .zero
            h2k hkM heval hpol (by simp [TrivialForm.canonicalPointMarker]))
      | one => simp [TrivialForm.polarity] at hpol
      | point q => exact False.elim (false_of_pointMarkers_ne K
          (.pointHyperplaneComplement p r hpr) (.point q)
            h2k hkM heval hpol (by simp [TrivialForm.canonicalPointMarker]))
      | pointComplement q => simp [TrivialForm.polarity] at hpol
      | hyperplane s => simp [TrivialForm.polarity] at hpol
      | hyperplaneComplement s =>
          exact
            (canonicalCovectorMarker_eq_of_hyperplaneComplement_and_samePolarity
              K s (.pointHyperplaneComplement p r hpr) h2k hkM
                (fun W => (heval W).symm) hpol.symm).symm
      | pointHyperplane q s hqs => simp [TrivialForm.polarity] at hpol
      | pointHyperplaneComplement q s hqs =>
          have hrs :=
            (point_and_covector_eq_of_pointHyperplaneComplement_evaluationsEqual
              K p q r s hpr hqs h2k hkM heval).2
          subst s
          rfl

end GrassmannDegreeOne
