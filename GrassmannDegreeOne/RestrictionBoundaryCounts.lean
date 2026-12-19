import GrassmannDegreeOne.RestrictionMarkerCoherence
import GrassmannDegreeOne.HyperplaneCoordinateCount

/-!
# Support counts at the one-spare-dimension boundary

On the Grassmannian of `k`-hyperplanes in a `(k+1)`-space, the support size of
a trivial form depends only on its constructor.  This file packages the exact
eight values and shows that their numerical separation implies the boundary
polarity theorem used by restriction Step 3.
-/

namespace GrassmannDegreeOne

open scoped LinearAlgebra.Projectivization

universe uᵥ

variable (𝔽 : Type*) [Field 𝔽] [Finite 𝔽]
variable (V : Type*) [AddCommGroup V] [Module 𝔽 V]

namespace TrivialForm

/-- Number of `k`-subspaces on which a trivial form takes value one. -/
noncomputable def evaluationSupportCard {k : ℕ}
    (t : TrivialForm 𝔽 V k) : ℕ :=
  Nat.card {W : Grassmannian 𝔽 V k //
    eval (𝔽 := 𝔽) (V := V) t W = 1}

omit [Finite 𝔽] in
@[simp]
theorem evaluationSupportCard_zero {k : ℕ} :
    evaluationSupportCard 𝔽 V (.zero : TrivialForm 𝔽 V k) = 0 := by
  simp [evaluationSupportCard, eval]

omit [Finite 𝔽] in
@[simp]
theorem evaluationSupportCard_one {k : ℕ} :
    evaluationSupportCard 𝔽 V (.one : TrivialForm 𝔽 V k) =
      Nat.card (Grassmannian 𝔽 V k) := by
  simp [evaluationSupportCard, eval]

/-- The eight expected support sizes in a `(k+1)`-space.  Here `A=[k]_q`,
`T=[k+1]_q`, and `Q=q^k=T-A`. -/
noncomputable def expectedCodimensionOneSupportCard {k : ℕ}
    (t : TrivialForm 𝔽 V k) : ℕ :=
  let A := projectivePointNumber 𝔽 k
  let T := projectivePointNumber 𝔽 (k + 1)
  let Q := Nat.card 𝔽 ^ k
  match t with
  | .zero => 0
  | .one => T
  | .point _ => A
  | .pointComplement _ => Q
  | .hyperplane _ => 1
  | .hyperplaneComplement _ => T - 1
  | .pointHyperplane _ _ _ => A + 1
  | .pointHyperplaneComplement _ _ _ => Q - 1

/-- Exact finite-projective incidence count needed at the boundary.  This is
the geometric part of the argument: total hyperplanes are `[k+1]_q`, those
through a point are `[k]_q`, one prescribed covector kernel contributes one,
and nonincidence makes the point and singleton supports disjoint. -/
def CodimensionOneExactSupportCounts (_universeWitness : Type uᵥ)
    (k : ℕ) : Prop :=
  ∀ (M : Type uᵥ) [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M],
    Module.finrank 𝔽 M = k + 1 →
      ∀ t : TrivialForm 𝔽 M k,
        evaluationSupportCard 𝔽 M t =
          expectedCodimensionOneSupportCard 𝔽 M t

/-- Pure arithmetic remainder: the four positive entries and four negative
entries in `expectedCodimensionOneSupportCard` are disjoint. -/
def CodimensionOneSupportArithmetic (_universeWitness : Type uᵥ)
    (k : ℕ) : Prop :=
  ∀ (M : Type uᵥ) [AddCommGroup M] [Module 𝔽 M],
    ∀ t s : TrivialForm 𝔽 M k,
      polarity 𝔽 M t ≠ polarity 𝔽 M s →
        expectedCodimensionOneSupportCard 𝔽 M t ≠
          expectedCodimensionOneSupportCard 𝔽 M s

omit [AddCommGroup V] [Module 𝔽 V] in
/-- Exact support counts plus their elementary numerical separation prove the
finite support-cardinality boundary lemma. -/
theorem codimensionOneSupportCardinalitySeparated_of_exactCounts
    {k : ℕ}
    (hcounts : CodimensionOneExactSupportCounts 𝔽 V k)
    (harith : CodimensionOneSupportArithmetic 𝔽 V k) :
    CodimensionOneSupportCardinalitySeparated 𝔽 V k := by
  intro M _ _ _ hdim t s hpol
  change evaluationSupportCard 𝔽 M t ≠ evaluationSupportCard 𝔽 M s
  rw [hcounts M hdim t, hcounts M hdim s]
  exact harith M t s hpol

omit [Field 𝔽] [Finite 𝔽] in
/-- The geometric-series identity behind the notation `Q=T-A`. -/
theorem projectivePointNumber_succ (k : ℕ) :
    projectivePointNumber 𝔽 (k + 1) =
      projectivePointNumber 𝔽 k + Nat.card 𝔽 ^ k := by
  unfold projectivePointNumber
  rw [Finset.sum_range_succ]

/-- A projective `k`-space has fewer points than the affine quantity `q^k`.
This elementary inequality is the key numerical fact separating the two
four-element support-size lists. -/
theorem projectivePointNumber_lt_pow (k : ℕ) (hk : 0 < k) :
    projectivePointNumber 𝔽 k < Nat.card 𝔽 ^ k := by
  have hq : 2 ≤ Nat.card 𝔽 := by
    have := Finite.one_lt_card (α := 𝔽)
    omega
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        have hq' : 1 < Nat.card 𝔽 := by omega
        simpa [projectivePointNumber, Finset.sum_range_succ] using hq'
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hlt := ih hkpos
        rw [projectivePointNumber_succ, pow_succ]
        have hdouble :
            Nat.card 𝔽 ^ k + Nat.card 𝔽 ^ k ≤
              Nat.card 𝔽 ^ k * Nat.card 𝔽 := by
          have hmul := Nat.mul_le_mul_left (Nat.card 𝔽 ^ k) hq
          calc
            Nat.card 𝔽 ^ k + Nat.card 𝔽 ^ k =
                Nat.card 𝔽 ^ k * 2 := by omega
            _ ≤ Nat.card 𝔽 ^ k * Nat.card 𝔽 := hmul
        omega

omit [Field 𝔽] [Finite 𝔽] in
/-- Over a field with at least three elements, twice the projective point
number is bounded by the corresponding affine power. -/
theorem two_mul_projectivePointNumber_le_pow (k : ℕ) (hk : 0 < k)
    (hq3 : 3 ≤ Nat.card 𝔽) :
    2 * projectivePointNumber 𝔽 k ≤ Nat.card 𝔽 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [projectivePointNumber_succ, pow_succ]
      by_cases hk0 : k = 0
      · subst k
        norm_num [projectivePointNumber]
        omega
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hprev := ih hkpos
        have hthree :
            3 * Nat.card 𝔽 ^ k ≤
              Nat.card 𝔽 * Nat.card 𝔽 ^ k :=
          Nat.mul_le_mul_right (Nat.card 𝔽 ^ k) hq3
        calc
          2 * (projectivePointNumber 𝔽 k + Nat.card 𝔽 ^ k) =
              2 * projectivePointNumber 𝔽 k + 2 * Nat.card 𝔽 ^ k := by
                omega
          _ ≤ Nat.card 𝔽 ^ k + 2 * Nat.card 𝔽 ^ k :=
            Nat.add_le_add_right hprev _
          _ = 3 * Nat.card 𝔽 ^ k := by omega
          _ ≤ Nat.card 𝔽 * Nat.card 𝔽 ^ k := hthree
          _ = Nat.card 𝔽 ^ k * Nat.card 𝔽 := Nat.mul_comm _ _

omit [Field 𝔽] [Finite 𝔽] in
/-- For a two-element field, `[k]_2 + 1 = 2^k`. -/
theorem projectivePointNumber_add_one_eq_pow_of_card_eq_two
    (k : ℕ) (hq2 : Nat.card 𝔽 = 2) :
    projectivePointNumber 𝔽 k + 1 = Nat.card 𝔽 ^ k := by
  induction k with
  | zero => simp [projectivePointNumber]
  | succ k ih =>
      rw [projectivePointNumber_succ]
      rw [hq2] at ih ⊢
      rw [pow_succ]
      omega

/-- The numerical part of boundary separation follows from `k ≥ 2` over
every finite field. -/
theorem codimensionOneSupportArithmetic (universeWitness : Type uᵥ)
    {k : ℕ} (h2k : 2 ≤ k) :
    CodimensionOneSupportArithmetic 𝔽 universeWitness k := by
  intro M _ _ t s hpol
  let A := projectivePointNumber 𝔽 k
  let Q := Nat.card 𝔽 ^ k
  have hq : 2 ≤ Nat.card 𝔽 := by
    have := Finite.one_lt_card (α := 𝔽)
    omega
  have hqA : Nat.card 𝔽 ≤ A := by
    unfold A projectivePointNumber
    have hmem : 1 ∈ Finset.range k := by simp; omega
    have hterm : Nat.card 𝔽 ^ 1 ≤
        ∑ i ∈ Finset.range k, Nat.card 𝔽 ^ i := by
      simpa using (Finset.single_le_sum
        (s := Finset.range k) (f := fun i => Nat.card 𝔽 ^ i)
        (fun i _ => Nat.zero_le (Nat.card 𝔽 ^ i)) hmem)
    have hterm' : Nat.card 𝔽 ≤
        ∑ i ∈ Finset.range k, Nat.card 𝔽 ^ i := by
      simpa [pow_one] using hterm
    exact hterm'
  have hA : 2 ≤ A := hq.trans hqA
  have hAQ : A < Q := by
    exact projectivePointNumber_lt_pow 𝔽 k (by omega)
  have hT : projectivePointNumber 𝔽 (k + 1) = A + Q := by
    exact projectivePointNumber_succ 𝔽 k
  have hQ4 : 4 ≤ Q := by
    change 2 ^ 2 ≤ Nat.card 𝔽 ^ k
    exact (Nat.pow_le_pow_left hq 2).trans
      (Nat.pow_le_pow_right (by omega) h2k)
  have hQsub : Q - 1 + 1 = Q := Nat.sub_add_cancel (by omega)
  have hTsub : A + Q - 1 + 1 = A + Q := Nat.sub_add_cancel (by omega)
  have hQsub' : Nat.card 𝔽 ^ k - 1 + 1 = Nat.card 𝔽 ^ k := by
    simpa [Q] using hQsub
  have hTsub' : projectivePointNumber 𝔽 k + Nat.card 𝔽 ^ k - 1 + 1 =
      projectivePointNumber 𝔽 k + Nat.card 𝔽 ^ k := by
    simpa [A, Q] using hTsub
  have hgap : Q - 1 ≠ A + 1 := by
    by_cases hq2 : Nat.card 𝔽 = 2
    · have heq := projectivePointNumber_add_one_eq_pow_of_card_eq_two 𝔽 k hq2
      dsimp [A, Q]
      omega
    · have hq3 : 3 ≤ Nat.card 𝔽 := by omega
      have htwice := two_mul_projectivePointNumber_le_pow 𝔽 k (by omega) hq3
      have hA3 : 3 ≤ A := hq3.trans hqA
      omega
  have hgap' : Nat.card 𝔽 ^ k - 1 ≠
      projectivePointNumber 𝔽 k + 1 := by
    simpa [A, Q] using hgap
  cases t <;> cases s <;>
    simp [polarity, expectedCodimensionOneSupportCard, hT, A, Q, hgap'] at hpol ⊢ <;>
    omega

omit [AddCommGroup V] [Module 𝔽 V] in
/-- Therefore the exact finite-projective support counts alone imply the
support-cardinality separation required by Step 3. -/
theorem codimensionOneSupportCardinalitySeparated_of_exactCounts_of_two_le
    {k : ℕ} (h2k : 2 ≤ k)
    (hcounts : CodimensionOneExactSupportCounts 𝔽 V k) :
    CodimensionOneSupportCardinalitySeparated 𝔽 V k :=
  codimensionOneSupportCardinalitySeparated_of_exactCounts 𝔽 V hcounts
    (codimensionOneSupportArithmetic 𝔽 V h2k)

omit [AddCommGroup V] [Module 𝔽 V] in
/-- It is enough to establish the exact constructor counts and the elementary
support arithmetic to obtain polarity uniqueness on every `(k+1)`-space. -/
theorem codimensionOnePolarityUnique_of_exactSupportCounts
    {k : ℕ}
    (hcounts : CodimensionOneExactSupportCounts 𝔽 V k)
    (harith : CodimensionOneSupportArithmetic 𝔽 V k) :
    CodimensionOnePolarityUnique 𝔽 V k :=
  codimensionOnePolarityUnique_of_supportCardinalitySeparated 𝔽 V
    (codimensionOneSupportCardinalitySeparated_of_exactCounts
      𝔽 V hcounts harith)

omit [AddCommGroup V] [Module 𝔽 V] in
/-- Boundary polarity uniqueness from the exact incidence counts, with the
sharp numerical hypothesis `2 ≤ k`. -/
theorem codimensionOnePolarityUnique_of_exactSupportCounts_of_two_le
    {k : ℕ} (h2k : 2 ≤ k)
    (hcounts : CodimensionOneExactSupportCounts 𝔽 V k) :
    CodimensionOnePolarityUnique 𝔽 V k :=
  codimensionOnePolarityUnique_of_supportCardinalitySeparated 𝔽 V
    (codimensionOneSupportCardinalitySeparated_of_exactCounts_of_two_le
      𝔽 V h2k hcounts)

end TrivialForm

end GrassmannDegreeOne
