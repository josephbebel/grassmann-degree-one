import GrassmannDegreeOne.PointIndicatorInjectivity
import GrassmannDegreeOne.RestrictionMarkerCoherence

/-!
# Pure point-marker uniqueness

This compact module proves marker uniqueness when both presentations are pure
point forms or both are pure complemented-point forms.  Comparisons with the
other same-polarity constructors are separated into
`PurePointMarkerSamePolarity`; mixed point-hyperplane presentations remain the
unproved residual of the general marker-uniqueness law.
-/

namespace GrassmannDegreeOne

variable (K : Type*) [Field K]

theorem canonicalPointMarker_eq_of_point_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.point p : TrivialForm K M k) (.point q)) :
    TrivialForm.canonicalPointMarker K M
        (.point p : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M
        (.point q : TrivialForm K M k) := by
  have hpq : p = q := point_eq_of_pointIndicator_eq K p q h1k hkM (fun W => by
    simpa [TrivialForm.eval] using heval W)
  subst q
  rfl

theorem canonicalPointMarker_eq_of_pointComplement_evaluationsEqual
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {k : ℕ} (p q : Point K M) (h1k : 1 ≤ k)
    (hkM : k + 1 ≤ Module.finrank K M)
    (heval : TrivialForm.EvaluationsEqual K M
      (.pointComplement p : TrivialForm K M k) (.pointComplement q)) :
    TrivialForm.canonicalPointMarker K M
        (.pointComplement p : TrivialForm K M k) =
      TrivialForm.canonicalPointMarker K M
        (.pointComplement q : TrivialForm K M k) := by
  have hpq : p = q := point_eq_of_pointIndicator_eq K p q h1k hkM (fun W => by
    have h := heval W
    simp only [TrivialForm.eval] at h
    linarith)
  subst q
  rfl

end GrassmannDegreeOne
