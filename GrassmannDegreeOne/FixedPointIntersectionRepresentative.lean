import GrassmannDegreeOne.CommonIntersectionMarkerFunctoriality

/-! # The fixed ambient representative in common-intersection models -/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

namespace RestrictionTable

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {n : ℕ}

/-- The actual representative `p.rep`, regarded in the left subtype model of
the intersection of two containers containing `p`. -/
noncomputable def fixedPointLeftIntersectionRep
    (p : Point K M)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p) :
    leftIntersection K M W.1 W'.1 := by
  have hpW : p.rep ∈ W.1.1 := W.2 (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep)
  exact ⟨⟨p.rep, hpW⟩, ⟨hpW, W'.2 (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep)⟩⟩

/-- The same actual representative in the right subtype model. -/
noncomputable def fixedPointRightIntersectionRep
    (p : Point K M)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p) :
    rightIntersection K M W.1 W'.1 := by
  have hpW' : p.rep ∈ W'.1.1 := W'.2 (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep)
  exact ⟨⟨p.rep, hpW'⟩, ⟨W.2 (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep), hpW'⟩⟩

/-- The common-intersection equivalence preserves the actual ambient
representative of the fixed point, not merely its projective class. -/
theorem intersectionLinearEquiv_fixedPointRep
    (p : Point K M)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p) :
    intersectionLinearEquiv (𝔽 := K) (V := M) W.1 W'.1
        (fixedPointLeftIntersectionRep K p W W') =
      fixedPointRightIntersectionRep K p W W' := by
  rfl

/-- Symmetric inverse form used when pulling right-hand functionals to the
left common-intersection model. -/
theorem intersectionLinearEquiv_symm_fixedPointRep
    (p : Point K M)
    (W W' : GrassmannGraph.fixedPointSet K M (k := n) p) :
    (intersectionLinearEquiv (𝔽 := K) (V := M) W.1 W'.1).symm
        (fixedPointRightIntersectionRep K p W W') =
      fixedPointLeftIntersectionRep K p W W' := by
  rfl

end RestrictionTable

end GrassmannDegreeOne
