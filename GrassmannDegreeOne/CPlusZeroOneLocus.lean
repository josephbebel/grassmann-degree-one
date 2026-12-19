import GrassmannDegreeOne.FourValueLineTypeBridge
import GrassmannDegreeOne.ProjectiveLinePointCount

/-!
# The zero-one locus after positive-palette orientation

For a coefficient function taking values in `C₊`, let `Z` be the projective
points whose coefficient is zero or one.  The six line patterns imply that
every projective line contains either one point of `Z` or all its `q+1`
points.  Consequently a line through two points of `Z` is contained in `Z`.

The final conversion of such a line-closed projective locus into a linear
subspace, and the standard fact that a subspace meeting every projective line
has codimension at most one, are exposed as two small geometric principles.
-/

namespace GrassmannDegreeOne.GeneralQ

open scoped BigOperators LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Finite K]
variable (V : Type*) [AddCommGroup V] [Module K V]

namespace CPlusZeroOneLocus

/-- Membership in the integral part `{0,1}` of the positive palette. -/
def InZeroOne (x : ℚ) : Prop := x = 0 ∨ x = 1

/-- The number of zero-or-one coefficients on a projective line. -/
noncomputable def zeroOneCount [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) : ℕ := by
  classical
  exact ((Finset.univ : Finset (ProjectiveLinePoint K V L)).filter
    (fun p ↦ InZeroOne (c p.1))).card

/-- The six arithmetic alternatives all have either one or `q+1`
zero-or-one entries. -/
theorem FourValueLineArithmetic.zeroOneMultiplicity
    {q : ℕ} (hq : 2 ≤ q)
    (D : FourValueLineTypeBridge.FourValueLineArithmetic q) :
    D.c + D.d = 1 ∨ D.c + D.d = q + 1 := by
  rcases D.classification hq with h | h | h | h | h | h
  <;> rcases h with ⟨ha, hb, hc, hd⟩
  <;> simp [hc, hd, Nat.add_comm]

/-- A line certificate together with the identification of its `c,d`
multiplicities with the actual `{0,1}` count.  This deliberately keeps the
finite counting construction separate from the numerical classification. -/
structure LineCertificate [Fintype (Point K V)]
    (c : Point K V → ℚ) (L : Grassmannian K V 2) where
  arithmetic : FourValueLineTypeBridge.FourValueLineArithmetic (Nat.card K)
  zeroOneCount_eq : zeroOneCount K V c L = arithmetic.c + arithmetic.d

/-- The global Step 2 arithmetic input after all coefficients have been
oriented into `C₊`. -/
structure LineCertificateFamily [Fintype (Point K V)]
    (c : Point K V → ℚ) where
  certificate : ∀ L : Grassmannian K V 2, LineCertificate K V c L

omit [Finite K] in
/-- The six patterns give the required one-or-full intersection dichotomy
on every line. -/
theorem zeroOneCount_one_or_full [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (D : LineCertificateFamily K V c) (L : Grassmannian K V 2) :
    zeroOneCount K V c L = 1 ∨
      zeroOneCount K V c L = Nat.card K + 1 := by
  rw [(D.certificate L).zeroOneCount_eq]
  exact FourValueLineArithmetic.zeroOneMultiplicity hK
    (D.certificate L).arithmetic

/-- Projective line-closure of the zero-one locus. -/
def IsLineClosed (c : Point K V → ℚ) : Prop :=
  ∀ (L : Grassmannian K V 2) (p q : Point K V),
    memSubspace K V p L.1 → memSubspace K V q L.1 → p ≠ q →
      InZeroOne (c p) → InZeroOne (c q) →
        ∀ r : Point K V, memSubspace K V r L.1 → InZeroOne (c r)

/-- The one-or-full count proves line-closure: two marked points rule out
the one-point alternative. -/
theorem isLineClosed_of_lineCounts [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hcount : ∀ L : Grassmannian K V 2,
      zeroOneCount K V c L = 1 ∨
        zeroOneCount K V c L = Nat.card K + 1) :
    IsLineClosed K V c := by
  classical
  intro L p q hpL hqL hpq hpZ hqZ r hrL
  let marked : Finset (ProjectiveLinePoint K V L) :=
    Finset.univ.filter (fun s ↦ InZeroOne (c s.1))
  let pL : ProjectiveLinePoint K V L := ⟨p, hpL⟩
  let qL : ProjectiveLinePoint K V L := ⟨q, hqL⟩
  have hpLqL : pL ≠ qL := by
    intro h
    exact hpq (congrArg Subtype.val h)
  have hpair : ({pL, qL} : Finset (ProjectiveLinePoint K V L)) ⊆ marked := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [marked, pL, hpZ]
    · simp [marked, qL, hqZ]
  have htwo : 2 ≤ marked.card := by
    have hle := Finset.card_le_card hpair
    simpa [hpLqL] using hle
  have hfull : marked.card = Nat.card K + 1 := by
    rcases hcount L with hone | hfull
    · have : marked.card = 1 := by simpa [marked, zeroOneCount] using hone
      omega
    · simpa [marked, zeroOneCount] using hfull
  have hmarkedUniv : marked = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (s := marked) (t := Finset.univ)
    · intro s hs
      simp
    · have hcard :
          (Finset.univ : Finset (ProjectiveLinePoint K V L)).card =
            marked.card := by
        calc
          (Finset.univ : Finset (ProjectiveLinePoint K V L)).card =
              Nat.card K + 1 := by
            simpa using projectiveLinePoint_card K V L
          _ = marked.card := hfull.symm
      exact hcard.le
  let rL : ProjectiveLinePoint K V L := ⟨r, hrL⟩
  have hrMarked : rL ∈ marked := by simp [hmarkedUniv]
  simpa [marked, rL] using hrMarked

omit [Finite K] in
/-- The zero-one locus meets every projective line. -/
theorem everyLine_meets_zeroOne [Fintype (Point K V)]
    (c : Point K V → ℚ)
    (hcount : ∀ L : Grassmannian K V 2,
      zeroOneCount K V c L = 1 ∨
        zeroOneCount K V c L = Nat.card K + 1) :
    ∀ L : Grassmannian K V 2,
      ∃ p : Point K V, memSubspace K V p L.1 ∧ InZeroOne (c p) := by
  classical
  intro L
  let marked : Finset (ProjectiveLinePoint K V L) :=
    Finset.univ.filter (fun s ↦ InZeroOne (c s.1))
  have hpos : 0 < marked.card := by
    rcases hcount L with hone | hfull
    · have hmarked : marked.card = 1 := by
        simpa [marked, zeroOneCount] using hone
      omega
    · have hmarked : marked.card = Nat.card K + 1 := by
        simpa [marked, zeroOneCount] using hfull
      omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p.1, p.2, by simpa [marked] using hp⟩

/-! ## Isolated projective-geometric residuals -/

/-- Realization of a line-closed projective point set by a linear subspace. -/
def LineClosedRealizationPrinciple : Prop :=
  ∀ c : Point K V → ℚ, IsLineClosed K V c →
    ∃ S : Submodule K V,
      ∀ p : Point K V, InZeroOne (c p) ↔ memSubspace K V p S

/-- A linear subspace meeting every projective line has codimension at most
one. -/
def LineMeetingCodimensionPrinciple [FiniteDimensional K V] : Prop :=
  ∀ S : Submodule K V,
    (∀ L : Grassmannian K V 2,
      ∃ p : Point K V, memSubspace K V p L.1 ∧ memSubspace K V p S) →
    Module.finrank K V ≤ Module.finrank K S + 1

/-- Complete reduction from the six line patterns to a zero-one subspace of
codimension zero or one, conditional only on the two standard geometric
principles isolated above. -/
theorem exists_zeroOne_subspace_codim_le_one
    [FiniteDimensional K V] [Fintype (Point K V)]
    (hK : 2 ≤ Nat.card K) (c : Point K V → ℚ)
    (D : LineCertificateFamily K V c)
    (hrealize : LineClosedRealizationPrinciple K V)
    (hcodim : LineMeetingCodimensionPrinciple K V) :
    ∃ S : Submodule K V,
      (∀ p : Point K V, InZeroOne (c p) ↔ memSubspace K V p S) ∧
      Module.finrank K V ≤ Module.finrank K S + 1 := by
  have hcounts := zeroOneCount_one_or_full K V hK c D
  obtain ⟨S, hS⟩ := hrealize c (isLineClosed_of_lineCounts K V c hcounts)
  refine ⟨S, hS, hcodim S ?_⟩
  intro L
  obtain ⟨p, hpL, hpZ⟩ := everyLine_meets_zeroOne K V c hcounts L
  exact ⟨p, hpL, (hS p).mp hpZ⟩

omit [Finite K] in
/-- The codimension bound has exactly the expected two numerical cases. -/
theorem zero_or_one_codimension [FiniteDimensional K V]
    (S : Submodule K V)
    (hcodim : Module.finrank K V ≤ Module.finrank K S + 1) :
    S = ⊤ ∨ Module.finrank K S + 1 = Module.finrank K V := by
  have hle : Module.finrank K S ≤ Module.finrank K V := Submodule.finrank_le S
  by_cases heq : Module.finrank K S = Module.finrank K V
  · exact Or.inl (Submodule.eq_top_of_finrank_eq heq)
  · right
    omega

end CPlusZeroOneLocus

end GrassmannDegreeOne.GeneralQ
