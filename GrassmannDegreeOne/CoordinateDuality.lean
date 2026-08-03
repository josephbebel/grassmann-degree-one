import GrassmannDegreeOne.GrassmannLinearEquivTransport
import GrassmannDegreeOne.HyperplaneCoordinateCount
import GrassmannDegreeOne.MainReduction

/-!
# Unconditional coordinate DOT duality

The projective counting argument proves DOT duality when both dimension and
codimension are positive.  This module specializes it to coordinate spaces
and closes the two degenerate endpoints directly: the zero- and full-
dimensional Grassmannians are singletons, so every Boolean function on them is
one of the constant trivial forms.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- DOT in dimension zero, where a finite-dimensional ambient Grassmannian
consists only of `⊥`. -/
theorem isDOT_zero [FiniteDimensional K V] [Fintype (Point K V)] :
    IsDOT K V 0 := by
  intro f hbool _
  let Wzero : Grassmannian K V 0 := ⟨⊥, by simp⟩
  rcases hbool Wzero with hzero | hone
  · refine ⟨.zero, funext fun W => ?_⟩
    have hW : W = Wzero := by
      apply Subtype.ext
      exact Submodule.finrank_eq_zero.mp W.2
    subst W
    simpa [TrivialForm.eval] using hzero
  · refine ⟨.one, funext fun W => ?_⟩
    have hW : W = Wzero := by
      apply Subtype.ext
      exact Submodule.finrank_eq_zero.mp W.2
    subst W
    simpa [TrivialForm.eval] using hone

/-- DOT in full dimension, where the Grassmannian consists only of `⊤`. -/
theorem isDOT_of_finrank_eq
    [FiniteDimensional K V] [Fintype (Point K V)]
    (n : ℕ) (hn : Module.finrank K V = n) : IsDOT K V n := by
  intro f hbool _
  let Wtop : Grassmannian K V n := ⟨⊤, by simpa [hn]⟩
  rcases hbool Wtop with hzero | hone
  · refine ⟨.zero, funext fun W => ?_⟩
    have hW : W = Wtop := by
      apply Subtype.ext
      apply Submodule.eq_top_of_finrank_eq
      rw [W.2, hn]
    subst W
    simpa [TrivialForm.eval] using hzero
  · refine ⟨.one, funext fun W => ?_⟩
    have hW : W = Wtop := by
      apply Subtype.ext
      apply Submodule.eq_top_of_finrank_eq
      rw [W.2, hn]
    subst W
    simpa [TrivialForm.eval] using hone

/-- The abstract finite-projective duality theorem supplies the coordinate
duality hypothesis used by `MainReduction`, including both degenerate
endpoints. -/
theorem coordinateDOTDuality : CoordinateDOTDuality K := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  intro a b ha hb hab
  let Vab := Fin (a + b) → K
  letI : FiniteDimensional K Vab := by
    dsimp [Vab]
    infer_instance
  let e : Module.Dual K Vab ≃ₗ[K] Vab :=
    (Module.Free.chooseBasis K Vab).toDualEquiv.symm
  letI : Finite (Module.Dual K Vab) :=
    Finite.of_injective e e.injective
  letI : Fintype (Point K Vab) := Fintype.ofFinite (Point K Vab)
  letI : Fintype (Point K (Module.Dual K Vab)) :=
    Fintype.ofFinite (Point K (Module.Dual K Vab))
  have hn : Module.finrank K Vab = a + b := by
    simpa [Vab] using (Module.finrank_fin_fun K (n := a + b))
  have hblt : b < a + b := by omega
  have habDOT : IsDOT K Vab b := by
    simpa [CoordinateDOT, Vab] using hab
  have hdual :=
    (isDOT_duality K Vab (a + b) b hn hb hblt).mp habDOT
  have hsub : (a + b) - b = a := by omega
  have hdualA : IsDOT K (Module.Dual K Vab) a := by
    simpa [hsub] using hdual
  have hcoordinate : IsDOT K Vab a :=
    (LinearEquivTransport.isDOT_iff K e a).mp hdualA
  rw [← Nat.add_comm a b]
  simpa [CoordinateDOT, Vab] using hcoordinate

/-- With coordinate duality discharged, the numerical main reduction has
exactly two remaining inputs: the eventual line theorem and restriction
Step 3. -/
theorem exists_main_bound_of_lineDOT_and_restriction
    (hbase : EventuallyLineDOT K)
    (hstep3 : CoordinateRestrictionStep3 K) :
    ∃ N : ℕ, ∀ {n k : ℕ}, N ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT K n k :=
  exists_main_bound_of_eventuallyLineDOT K hbase hstep3
    (coordinateDOTDuality K)

end GrassmannDegreeOne
