import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

/-!
# Basic definitions

The finite Grassmannian, its point-incidence functions, and Boolean degree-one
functions. The main development specializes the ambient space to `Fin n → 𝔽`.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

/-- The subspaces of `V` of dimension `k`. -/
def Grassmannian (k : ℕ) := {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k}

/-- Projective points of `V`. -/
abbrev Point := Projectivization 𝔽 V

/-- Incidence between a projective point and a linear subspace. -/
def memSubspace (p : Point 𝔽 V) (W : Submodule 𝔽 V) : Prop :=
  p.submodule ≤ W

noncomputable instance (p : Point 𝔽 V) (W : Submodule 𝔽 V) :
    Decidable (memSubspace 𝔽 V p W) :=
  Classical.dec _

/-- The degree-one coordinate belonging to a projective point. -/
noncomputable def pointIndicator {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) : ℝ :=
  if memSubspace 𝔽 V p W.1 then 1 else 0

/-- A real-valued function on a Grassmannian is Boolean if every value is `0` or `1`. -/
def IsBoolean {k : ℕ} (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∀ W, f W = 0 ∨ f W = 1

/-- A function has degree at most one when it is a linear combination of point indicators. -/
def HasDegreeOne [Fintype (Point 𝔽 V)] {k : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∃ c : Point 𝔽 V → ℝ, ∀ W, f W = ∑ p, c p * pointIndicator 𝔽 V p W

end GrassmannDegreeOne
