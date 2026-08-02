import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Boolean degree-one functions on the Johnson scheme

This file gives the set-system version of degree one and records the four
trivial Boolean functions.  The main theorem is Theorem A.1 of the paper.
-/

namespace GrassmannDegreeOne.Johnson

open scoped BigOperators

/-- The Johnson scheme `J(n,k)`, represented by the `k`-subsets of `Fin n`. -/
abbrev Scheme (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- The coordinate function which records whether `i` belongs to a set. -/
def coordinate {n k : ℕ} (i : Fin n) (S : Scheme n k) : ℝ :=
  if i ∈ S.1 then 1 else 0

/-- A real-valued function on `J(n,k)` is Boolean if all its values are zero or one. -/
def IsBoolean {n k : ℕ} (f : Scheme n k → ℝ) : Prop :=
  ∀ S, f S = 0 ∨ f S = 1

/-- A function on `J(n,k)` has degree at most one if it is a linear
combination of the coordinate functions.  A separate constant term is
unnecessary, since the coordinates sum to `k` on the scheme. -/
def HasDegreeOne {n k : ℕ} (f : Scheme n k → ℝ) : Prop :=
  ∃ c : Fin n → ℝ, ∀ S, f S = ∑ i ∈ S.1, c i

/-- The four kinds of trivial Boolean degree-one functions. -/
def IsTrivial {n k : ℕ} (f : Scheme n k → ℝ) : Prop :=
  f = 0 ∨ f = 1 ∨ ∃ i : Fin n, f = coordinate i ∨ f = 1 - coordinate i

lemma sum_coordinate {n k : ℕ} (S : Scheme n k) :
    ∑ i : Fin n, coordinate i S = k := by
  simp [coordinate, ← S.2]

lemma coordinate_isBoolean {n k : ℕ} (i : Fin n) :
    IsBoolean (coordinate (k := k) i) := by
  intro S
  by_cases hi : i ∈ S.1 <;> simp [coordinate, hi]

lemma coordinate_hasDegreeOne {n k : ℕ} (i : Fin n) :
    HasDegreeOne (coordinate (k := k) i) := by
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
  intro S
  simp [coordinate]

lemma one_sub_coordinate_isBoolean {n k : ℕ} (i : Fin n) :
    IsBoolean (1 - coordinate (k := k) i) := by
  intro S
  by_cases hi : i ∈ S.1 <;> simp [coordinate, hi]

lemma zero_isBoolean {n k : ℕ} : IsBoolean (0 : Scheme n k → ℝ) := by
  intro S
  exact Or.inl rfl

lemma one_isBoolean {n k : ℕ} : IsBoolean (1 : Scheme n k → ℝ) := by
  intro S
  exact Or.inr rfl

private lemma boolean_sub (a b : ℝ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) :
    a - b = -1 ∨ a - b = 0 ∨ a - b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma scheme_nonempty {n k : ℕ} (hkn : k ≤ n) : Nonempty (Scheme n k) := by
  classical
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
  exact ⟨⟨S, hS⟩⟩

private lemma exists_scheme_avoiding {n k : ℕ} (hkn : k < n) (i : Fin n) :
    ∃ S : Scheme n k, i ∉ S.1 := by
  classical
  have hcard : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by simp
  have hk : k ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
    rw [hcard]
    omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨⟨S, hScard⟩, ?_⟩
  intro hi
  have := hS hi
  simp at this

private lemma exists_scheme_containing {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) : ∃ S : Scheme n k, i ∈ S.1 := by
  classical
  have hcard : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by simp
  have hsmall : k - 1 ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
    rw [hcard]
    omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hsmall
  have hiT : i ∉ T := by
    intro hi
    have := hT hi
    simp at this
  exact ⟨⟨insert i T, by simp [hiT, hTcard, hk]⟩, by simp⟩

/-- The one-element exchange calculation used in Theorem A.1. -/
private lemma coefficient_sub_mem {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (c : Fin n → ℝ) (f : Scheme n k → ℝ)
    (hc : ∀ S, f S = ∑ i ∈ S.1, c i) (hbool : IsBoolean f)
    {i j : Fin n} (hij : i ≠ j) :
    c i - c j = -1 ∨ c i - c j = 0 ∨ c i - c j = 1 := by
  classical
  let U := (Finset.univ : Finset (Fin n)) \ {i, j}
  have hU : U.card = n - 2 := by
    simp [U, Finset.card_sdiff, hij]
  have hsmall : k - 1 ≤ U.card := by
    rw [hU]
    omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hsmall
  have hiT : i ∉ T := by
    intro hi
    have := hTU hi
    simp [U] at this
  have hjT : j ∉ T := by
    intro hj
    have := hTU hj
    simp [U] at this
  let Si : Scheme n k := ⟨insert i T, by simp [hiT, hTcard, hk]⟩
  let Sj : Scheme n k := ⟨insert j T, by simp [hjT, hTcard, hk]⟩
  have hd := boolean_sub (f Si) (f Sj) (hbool Si) (hbool Sj)
  rw [hc Si, hc Sj] at hd
  simpa [Si, Sj, hiT, hjT, Finset.sum_insert] using hd

/-- Pairwise coefficient differences in `{-1,0,1}` force all coefficients to
lie in two consecutive levels. -/
private lemma coefficients_two_levels {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ)
    (hdiff : ∀ {i j : Fin n}, i ≠ j →
      c i - c j = -1 ∨ c i - c j = 0 ∨ c i - c j = 1) :
    ∃ a : ℝ, ∀ i, c i = a ∨ c i = a + 1 := by
  let b : Fin n := ⟨0, hn⟩
  have hbase (i : Fin n) :
      c i - c b = -1 ∨ c i - c b = 0 ∨ c i - c b = 1 := by
    by_cases hib : i = b
    · subst i
      exact Or.inr (Or.inl (by ring))
    · exact hdiff hib
  by_cases hm : ∃ i, c i - c b = -1
  · obtain ⟨m, hm⟩ := hm
    refine ⟨c b - 1, ?_⟩
    intro i
    rcases hbase i with hi | hi | hi
    · left; linarith
    · right; linarith
    · exfalso
      by_cases him : i = m
      · subst i; linarith
      · rcases @hdiff i m him with h | h | h <;> linarith
  · refine ⟨c b, ?_⟩
    intro i
    rcases hbase i with hi | hi | hi
    · exact False.elim (hm ⟨i, hi⟩)
    · left; linarith
    · right; linarith

/-- The two-element exchange calculation used in Theorem A.1. -/
private lemma coefficient_pair_sub_mem {n k : ℕ} (hk : 2 ≤ k) (hcodim : k + 2 ≤ n)
    (c : Fin n → ℝ) (f : Scheme n k → ℝ)
    (hc : ∀ S, f S = ∑ i ∈ S.1, c i) (hbool : IsBoolean f)
    {i j u v : Fin n} (hij : i ≠ j) (hiu : i ≠ u) (hiv : i ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (huv : u ≠ v) :
    c i + c j - c u - c v = -1 ∨
      c i + c j - c u - c v = 0 ∨ c i + c j - c u - c v = 1 := by
  classical
  let U := (Finset.univ : Finset (Fin n)) \ {i, j, u, v}
  have hU : U.card = n - 4 := by
    have hE : ({i, j, u, v} : Finset (Fin n)).card = 4 := by
      simp [hij, hiu, hiv, hju, hjv, huv]
    change ((Finset.univ : Finset (Fin n)) \ {i, j, u, v}).card = n - 4
    rw [Finset.card_sdiff]
    simp [hE]
  have hsmall : k - 2 ≤ U.card := by
    rw [hU]
    omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hsmall
  have hiT : i ∉ T := by
    intro h
    have := hTU h
    simp [U] at this
  have hjT : j ∉ T := by
    intro h
    have := hTU h
    simp [U] at this
  have huT : u ∉ T := by
    intro h
    have := hTU h
    simp [U] at this
  have hvT : v ∉ T := by
    intro h
    have := hTU h
    simp [U] at this
  let Sij : Scheme n k :=
    ⟨insert i (insert j T), by simp [hiT, hjT, hij, hTcard]; omega⟩
  let Suv : Scheme n k :=
    ⟨insert u (insert v T), by simp [huT, hvT, huv, hTcard]; omega⟩
  have hd := boolean_sub (f Sij) (f Suv) (hbool Sij) (hbool Suv)
  rw [hc Sij, hc Suv] at hd
  have hiJT : i ∉ insert j T := by simp [hij, hiT]
  have huVT : u ∉ insert v T := by simp [huv, huT]
  dsimp only [Sij, Suv] at hd
  rw [Finset.sum_insert hiJT, Finset.sum_insert hjT,
    Finset.sum_insert huVT, Finset.sum_insert hvT] at hd
  rcases hd with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

private lemma one_level_is_unique {n : ℕ} (c : Fin n → ℝ) (a : ℝ)
    (hpair : ∀ {i j u v : Fin n}, i ≠ j → i ≠ u → i ≠ v →
      j ≠ u → j ≠ v → u ≠ v →
      c i + c j - c u - c v = -1 ∨
        c i + c j - c u - c v = 0 ∨ c i + c j - c u - c v = 1) :
    (∀ ⦃i j⦄, c i = a + 1 → c j = a + 1 → i = j) ∨
      (∀ ⦃i j⦄, c i = a → c j = a → i = j) := by
  classical
  by_cases hhigh : ∀ ⦃i j⦄, c i = a + 1 → c j = a + 1 → i = j
  · exact Or.inl hhigh
  · right
    push_neg at hhigh
    obtain ⟨i, j, hi, hj, hij⟩ := hhigh
    intro u v hu hv
    by_contra huv
    have hiu : i ≠ u := by intro h; subst u; linarith
    have hiv : i ≠ v := by intro h; subst v; linarith
    have hju : j ≠ u := by intro h; subst u; linarith
    have hjv : j ≠ v := by intro h; subst v; linarith
    rcases hpair hij hiu hiv hju hjv huv with h | h | h <;> linarith

/-!
The converse classification is proved by exchanges.  Swapping `i` for `j`
in a `k`-set shows that every coefficient difference is in `{-1,0,1}`.
Swapping two elements at once then shows that, after subtracting the smallest
coefficient, at most one coefficient is `1`, or at most one is `0`.
-/

/-- Theorem A.1: if both `k` and its codimension are at least two, the only
Boolean degree-one functions on `J(n,k)` are `0`, `1`, a coordinate, and the
complement of a coordinate. -/
theorem boolean_degreeOne_classification {n k : ℕ}
    (hk : 2 ≤ k) (hcodim : k + 2 ≤ n) (f : Scheme n k → ℝ)
    (hbool : IsBoolean f) (hdeg : HasDegreeOne f) : IsTrivial f := by
  classical
  obtain ⟨c, hc⟩ := hdeg
  have hkn : k < n := by omega
  have hn : 1 ≤ n := by omega
  have hdiff : ∀ {i j : Fin n}, i ≠ j →
      c i - c j = -1 ∨ c i - c j = 0 ∨ c i - c j = 1 :=
    fun {_ _} hij ↦ coefficient_sub_mem (by omega) hkn c f hc hbool hij
  obtain ⟨a, hlevels⟩ := coefficients_two_levels hn c hdiff
  have hpair : ∀ {i j u v : Fin n}, i ≠ j → i ≠ u → i ≠ v →
      j ≠ u → j ≠ v → u ≠ v →
      c i + c j - c u - c v = -1 ∨
        c i + c j - c u - c v = 0 ∨ c i + c j - c u - c v = 1 :=
    fun {_ _ _ _} hij hiu hiv hju hjv huv ↦
      coefficient_pair_sub_mem hk hcodim c f hc hbool hij hiu hiv hju hjv huv
  rcases one_level_is_unique c a hpair with hhigh | hlow
  · by_cases hex : ∃ i, c i = a + 1
    · obtain ⟨i₀, hi₀⟩ := hex
      have cshape (i : Fin n) : c i = a + if i = i₀ then 1 else 0 := by
        by_cases hi : i = i₀
        · subst i; simp [hi₀]
        · have : c i = a := by
            rcases hlevels i with h | h
            · exact h
            · exact False.elim (hi (hhigh h hi₀))
          simp [hi, this]
      obtain ⟨S₀, hiS₀⟩ := exists_scheme_avoiding hkn i₀
      obtain ⟨S₁, hiS₁⟩ :=
        exists_scheme_containing (k := k) (by omega) (by omega) i₀
      have eval (S : Scheme n k) :
          f S = (k : ℝ) * a + coordinate i₀ S := by
        rw [hc]
        simp_rw [cshape, Finset.sum_add_distrib]
        simp [coordinate, S.2]
      have ha0 : (k : ℝ) * a = 0 := by
        have h0 := hbool S₀
        have h1 := hbool S₁
        rw [eval S₀] at h0
        rw [eval S₁] at h1
        simp only [coordinate, hiS₀, hiS₁, if_false, if_true, add_zero] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> linarith
      right; right
      refine ⟨i₀, Or.inl ?_⟩
      funext S
      rw [eval, ha0, zero_add]
    · have call (i : Fin n) : c i = a := by
        rcases hlevels i with h | h
        · exact h
        · exact False.elim (hex ⟨i, h⟩)
      let S : Scheme n k := Classical.choice (scheme_nonempty (by omega))
      have fconst (T : Scheme n k) : f T = (k : ℝ) * a := by
        rw [hc]
        simp_rw [call]
        simp [T.2]
      rcases hbool S with hS | hS
      · left
        funext T
        rw [fconst, ← fconst S, hS]
        rfl
      · right; left
        funext T
        rw [fconst, ← fconst S, hS]
        rfl
  · by_cases hex : ∃ i, c i = a
    · obtain ⟨i₀, hi₀⟩ := hex
      have cshape (i : Fin n) : c i = a + 1 - if i = i₀ then 1 else 0 := by
        by_cases hi : i = i₀
        · subst i; simp [hi₀]
        · have : c i = a + 1 := by
            rcases hlevels i with h | h
            · exact False.elim (hi (hlow h hi₀))
            · exact h
          simp [hi, this]
      obtain ⟨S₀, hiS₀⟩ := exists_scheme_avoiding hkn i₀
      obtain ⟨S₁, hiS₁⟩ :=
        exists_scheme_containing (k := k) (by omega) (by omega) i₀
      have eval (S : Scheme n k) :
          f S = (k : ℝ) * (a + 1) - coordinate i₀ S := by
        rw [hc]
        simp_rw [cshape]
        simp [Finset.sum_sub_distrib, coordinate, S.2]
      have ha1 : (k : ℝ) * (a + 1) = 1 := by
        have h0 := hbool S₀
        have h1 := hbool S₁
        rw [eval S₀] at h0
        rw [eval S₁] at h1
        simp only [coordinate, hiS₀, hiS₁, if_false, if_true, sub_zero] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> linarith
      right; right
      refine ⟨i₀, Or.inr ?_⟩
      funext S
      rw [eval, ha1]
      rfl
    · have call (i : Fin n) : c i = a + 1 := by
        rcases hlevels i with h | h
        · exact False.elim (hex ⟨i, h⟩)
        · exact h
      let S : Scheme n k := Classical.choice (scheme_nonempty (by omega))
      have fconst (T : Scheme n k) : f T = (k : ℝ) * (a + 1) := by
        rw [hc]
        simp_rw [call]
        simp [T.2]
      rcases hbool S with hS | hS
      · left
        funext T
        rw [fconst, ← fconst S, hS]
        rfl
      · right; left
        funext T
        rw [fconst, ← fconst S, hS]
        rfl

end GrassmannDegreeOne.Johnson
