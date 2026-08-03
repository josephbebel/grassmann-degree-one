import GrassmannDegreeOne.BinaryDOTComposition
import GrassmannDegreeOne.TrivialFormUniqueness

/-!
# From the binary base case to all parameters

This file records the precise formal implication of Proposition 5.1 for
general binary Grassmann schemes.  We use the paper's notation
`J₂(a;b) = J₂(a+b,b)`: restriction Step 3 increases `a`, and DOT duality
interchanges `a` and `b`.

The restriction machinery already proves preservation of Booleanity and
degree one under restriction, constructs local trivializations, and develops
their propagation interfaces.  The final local-to-global reconstruction of
Step 3 and the linear-algebraic DOT duality are not yet complete, so they are
kept as explicit named propositions below.  The small bridge identifying the
specialized conclusion `Binary.DOT` with the general coordinate-space
definition at `(n,k) = (4,2)` is proved here.
-/

namespace GrassmannDegreeOne.Binary

/-- Degree-one triviality of the binary coordinate Grassmann scheme
`J₂(n,k)`. -/
noncomputable def DegreeOneTrivial (n k : ℕ) : Prop :=
  letI := Fintype.ofFinite
    (GrassmannDegreeOne.Point (ZMod 2) (Fin n → ZMod 2))
  GrassmannDegreeOne.IsDOT (ZMod 2) (Fin n → ZMod 2) k

/-- The still-missing conclusion of restriction Step 3, stated in the
`J₂(a;b)` parameterization used in the paper.

The hypotheses `2 ≤ a,b` are exactly the nondegenerate range in which the
restriction-table propagation is intended to apply. -/
def BinaryRestrictionStep3 : Prop :=
  ∀ {a b a' : ℕ},
    2 ≤ a → 2 ≤ b → a ≤ a' →
      DegreeOneTrivial (a + b) b →
        DegreeOneTrivial (a' + b) b

/-- DOT is preserved by orthogonal-complement duality, in `J₂(a;b)`
notation. -/
def BinaryDOTDuality : Prop :=
  ∀ a b : ℕ,
    DegreeOneTrivial (a + b) b →
      DegreeOneTrivial (b + a) a

/-! ## Identifying the specialized base statement -/

/-- The nonzero functional whose kernel is the intrinsic binary plane `H`. -/
noncomputable def planeCovectorFunctional (H : Plane4) : Module.Dual FanoField V4 :=
  binaryDotForm (planeNormal H)

theorem planeCovectorFunctional_ne_zero (H : Plane4) :
    planeCovectorFunctional H ≠ 0 := by
  intro hzero
  apply planeNormal_ne_zero H
  apply binaryDotForm_nondegenerate
  intro x
  have hx := congrArg (fun φ : Module.Dual FanoField V4 ↦ φ x) hzero
  simpa [planeCovectorFunctional] using hx

/-- The projective covector canonically chosen from the normal of `H`. -/
noncomputable def planeCovector (H : Plane4) :
    GrassmannDegreeOne.Covector FanoField V4 :=
  Projectivization.mk FanoField (planeCovectorFunctional H)
    (planeCovectorFunctional_ne_zero H)

/-- The coannihilator of the normal covector is exactly the original
three-dimensional plane. -/
theorem planeCovector_dualCoannihilator (H : Plane4) :
    (planeCovector H).submodule.dualCoannihilator = H.1 := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    rw [planeCovector, Projectivization.submodule_mk,
      RestrictionTable.mem_span_dualCoannihilator_iff]
    change binaryDotForm (planeNormal H) x = 0
    simpa [binaryDotForm, dotProduct_comm] using
      planeNormal_mem_annihilator H x hx
  · have hdim :=
      TrivialForm.finrank_covectorKernel_add_one FanoField V4
        (planeCovector H)
    rw [H.2]
    have hV4 : Module.finrank FanoField V4 = 4 :=
      Module.finrank_fin_fun FanoField
    rw [hV4] at hdim
    have hkernel : Module.finrank FanoField
        (planeCovector H).submodule.dualCoannihilator = 3 := by
      omega
    exact hkernel.symm

/-- The specialized plane indicator and the general covector-kernel
indicator agree pointwise. -/
theorem binaryHyperplaneIndicator_eq_covectorIndicator
    (H : Plane4) (L : Line4) :
    Binary.hyperplaneIndicator H L =
      GrassmannDegreeOne.hyperplaneIndicator FanoField V4
        (planeCovector H) L := by
  classical
  simp only [Binary.hyperplaneIndicator,
    GrassmannDegreeOne.hyperplaneIndicator]
  rw [planeCovector_dualCoannihilator H]

/-- Convert any of the specialized eight binary forms into the general
projective-point/covector `TrivialForm` presentation. -/
theorem binaryIsTrivial_implies_generalIsTrivial {f : Line4 → ℝ}
    (hf : Binary.IsTrivial f) :
    GrassmannDegreeOne.IsTrivial FanoField V4 f := by
  rcases hf with hzero | hone | hpoint | hplane | hcombined
  · refine ⟨TrivialForm.zero, ?_⟩
    simpa [TrivialForm.eval] using hzero
  · refine ⟨TrivialForm.one, ?_⟩
    simpa [TrivialForm.eval] using hone
  · obtain ⟨p, hp | hp⟩ := hpoint
    · refine ⟨TrivialForm.point p, ?_⟩
      simpa [TrivialForm.eval] using hp
    · refine ⟨TrivialForm.pointComplement p, ?_⟩
      simpa [TrivialForm.eval] using hp
  · obtain ⟨H, hH | hH⟩ := hplane
    · refine ⟨TrivialForm.hyperplane (planeCovector H), ?_⟩
      rw [hH]
      funext L
      exact binaryHyperplaneIndicator_eq_covectorIndicator H L
    · refine ⟨TrivialForm.hyperplaneComplement (planeCovector H), ?_⟩
      rw [hH]
      funext L
      change 1 - Binary.hyperplaneIndicator H L =
        1 - GrassmannDegreeOne.hyperplaneIndicator FanoField V4
          (planeCovector H) L
      rw [binaryHyperplaneIndicator_eq_covectorIndicator H L]
  · obtain ⟨p, H, hpH, hsum | hcomplement⟩ := hcombined
    · have hpCovector :
          ¬GrassmannDegreeOne.Incident FanoField V4 p (planeCovector H) := by
        simpa [GrassmannDegreeOne.Incident,
          planeCovector_dualCoannihilator H] using hpH
      refine ⟨TrivialForm.pointHyperplane p (planeCovector H) hpCovector, ?_⟩
      rw [hsum]
      funext L
      change GrassmannDegreeOne.pointIndicator FanoField V4 p L +
          Binary.hyperplaneIndicator H L =
        GrassmannDegreeOne.pointIndicator FanoField V4 p L +
          GrassmannDegreeOne.hyperplaneIndicator FanoField V4
            (planeCovector H) L
      rw [binaryHyperplaneIndicator_eq_covectorIndicator H L]
    · have hpCovector :
          ¬GrassmannDegreeOne.Incident FanoField V4 p (planeCovector H) := by
        simpa [GrassmannDegreeOne.Incident,
          planeCovector_dualCoannihilator H] using hpH
      refine ⟨TrivialForm.pointHyperplaneComplement p (planeCovector H)
        hpCovector, ?_⟩
      rw [hcomplement]
      funext L
      change 1 - GrassmannDegreeOne.pointIndicator FanoField V4 p L -
          Binary.hyperplaneIndicator H L =
        1 - GrassmannDegreeOne.pointIndicator FanoField V4 p L -
          GrassmannDegreeOne.hyperplaneIndicator FanoField V4
            (planeCovector H) L
      rw [binaryHyperplaneIndicator_eq_covectorIndicator H L]

/-- The specialized eight-form conclusion used by Proposition 5.1 implies
the general projective-point/covector definition of DOT on `J₂(4,2)`.

The proof below identifies an intrinsic three-subspace with the kernel of its
chosen nonzero normal covector. -/
def Proposition51CoordinateBridge : Prop :=
  DOT → DegreeOneTrivial 4 2

/-- Proposition 5.1 supplies the general coordinate DOT base case. -/
theorem proposition51CoordinateBridge : Proposition51CoordinateBridge := by
  intro hDOT
  unfold DegreeOneTrivial
  intro f hbool hdegree
  exact binaryIsTrivial_implies_generalIsTrivial
    (hDOT f hbool hdegree)

/-- Step 3 and duality propagate the coordinate base case `J₂(4,2)` to
every `J₂(n,k)` with `k ≥ 2` and codimension at least two. -/
theorem degreeOneTrivial_of_base_step3_duality
    (hstep3 : BinaryRestrictionStep3)
    (hduality : BinaryDOTDuality)
    (hbase : DegreeOneTrivial 4 2)
    {n k : ℕ} (hk : 2 ≤ k) (hcodim : 2 ≤ n - k) :
    DegreeOneTrivial n k := by
  unfold BinaryRestrictionStep3 at hstep3
  unfold BinaryDOTDuality at hduality
  have hkn : k ≤ n := by omega
  let a := n - k
  have ha : 2 ≤ a := hcodim
  have hbase' : DegreeOneTrivial (2 + 2) 2 := by
    simpa using hbase
  have h₁ : DegreeOneTrivial (a + 2) 2 :=
    hstep3 (a := 2) (b := 2) (a' := a)
      (by omega) (by omega) ha hbase'
  have h₂ : DegreeOneTrivial (2 + a) a :=
    hduality a 2 h₁
  have h₃ : DegreeOneTrivial (k + a) a :=
    hstep3 (a := 2) (b := a) (a' := k)
      (by omega) ha hk h₂
  have h₄ : DegreeOneTrivial (a + k) k :=
    hduality k a h₃
  simpa [a, Nat.sub_add_cancel hkn] using h₄

/-- Precise implication of Proposition 5.1 for all nondegenerate binary
parameters, conditional only on the explicitly named Step-3 and duality
bridges. -/
theorem all_binary_degreeOneTrivial_of_proposition51
    (hstep3 : BinaryRestrictionStep3)
    (hduality : BinaryDOTDuality)
    (hproposition51 : DOT)
    {n k : ℕ} (hk : 2 ≤ k) (hcodim : 2 ≤ n - k) :
    DegreeOneTrivial n k := by
  apply degreeOneTrivial_of_base_step3_duality hstep3 hduality
    (proposition51CoordinateBridge hproposition51) hk hcodim

/-- Equivalent symmetric numerical form of the binary corollary. -/
theorem all_binary_degreeOneTrivial_of_min_two
    (hstep3 : BinaryRestrictionStep3)
    (hduality : BinaryDOTDuality)
    (hproposition51 : DOT)
    {n k : ℕ} (hrange : 2 ≤ min k (n - k)) :
    DegreeOneTrivial n k := by
  exact all_binary_degreeOneTrivial_of_proposition51
    hstep3 hduality hproposition51
    (hrange.trans (min_le_left _ _))
    (hrange.trans (min_le_right _ _))

/-- A compact package of the two formal bridges still needed to turn the
specialized base proposition into the all-parameter theorem. -/
structure BinaryAllParametersBridges : Prop where
  restrictionStep3 : BinaryRestrictionStep3
  duality : BinaryDOTDuality

theorem BinaryAllParametersBridges.all_parameters
    (h : BinaryAllParametersBridges) (hbase : DOT)
    {n k : ℕ} (hrange : 2 ≤ min k (n - k)) :
    DegreeOneTrivial n k :=
  all_binary_degreeOneTrivial_of_min_two
    h.restrictionStep3 h.duality hbase hrange

end GrassmannDegreeOne.Binary
