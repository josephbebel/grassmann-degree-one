import GrassmannDegreeOne.Basic

/-!
# The projective Ramsey input

This file isolates the Graham--Leeb--Rothschild statement used by the general
Grassmann-scheme classification.  Keeping the interface small lets the rest of
the formalization depend on the exact Ramsey consequence it needs.
-/

namespace GrassmannDegreeOne.ProjectiveRamsey

open scoped LinearAlgebra.Projectivization

variable (𝔽 : Type*) [Field 𝔽] [Finite 𝔽]

/-- A coloring of the projective points of `𝔽ⁿ` has a monochromatic
`m`-dimensional linear subspace. -/
def HasMonochromaticSubspace {n r m : ℕ}
    (color : Projectivization 𝔽 (Fin n → 𝔽) → Fin r) : Prop :=
  ∃ W : Submodule 𝔽 (Fin n → 𝔽), Module.finrank 𝔽 W = m ∧
    ∃ a : Fin r, ∀ p : Projectivization 𝔽 (Fin n → 𝔽),
      p.submodule ≤ W → color p = a

/-- The projective-point case of the finite vector-space Ramsey theorem
(Graham--Leeb--Rothschild).  Finiteness of the ground field is essential. -/
def Statement : Prop :=
  ∀ (r m : ℕ), 0 < r →
    ∃ n : ℕ, ∀ color : Projectivization 𝔽 (Fin n → 𝔽) → Fin r,
      HasMonochromaticSubspace 𝔽 (m := m) color

end GrassmannDegreeOne.ProjectiveRamsey
