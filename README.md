# Boolean degree-one functions on the Grassmann scheme

This Lean 4 repository formalizes Yuval Filmus's exposition
*Boolean degree one functions on the Grassmann scheme*.  The exposition gives
a mostly self-contained account of Ihringer's eventual classification theorem,
an optimal treatment over `𝔽₂`, an explicit nontrivial example over `𝔽₃`, and
the corresponding classification on the Johnson scheme.  It also derives the
affine and projective Ramsey inputs from Hales--Jewett.

The formalization follows the mathematical organization of the exposition,
but not always its file organization.  In particular, long arguments such as
coefficient isolation and restriction are split into small reusable modules.
The root import is [`GrassmannDegreeOne.lean`](GrassmannDegreeOne.lean).

This fork adapts [Yuval Filmus's formalization](https://github.com/YuvalFilmus/grassmann-degree-one)
to Lean and mathlib 4.37.0 for use by [lean-pcp-ug](https://github.com/josephbebel/lean-pcp-ug).
The `v4.37.0` tag identifies the compatible Lean toolchain.
See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the license and attribution.

All labels and theorem numbers below refer to the current version of the
exposition.

## Translation of notation

The Lean development is stated over an arbitrary finite field `K`.  Its
coordinate model for `𝔽_q^n` is `Fin n → K`, with `q = Nat.card K`.

| Exposition | Lean |
| --- | --- |
| `J_q(n,k)` | `Grassmannian K (Fin n → K) k` |
| a point `p` | `Point K V`, mathlib's projectivization of `V` |
| `x_p` | `pointIndicator K V p` |
| a projective hyperplane parameter `r` | `Covector K V`, a projective nonzero linear functional |
| `y_r` | `hyperplaneIndicator K V r` |
| Boolean | `IsBoolean K V f` |
| degree one (more precisely, degree at most one) | `HasDegreeOne K V f` |
| trivial | `IsTrivial K V f` |
| `J_q(n,k)` is DOT | `CoordinateDOT K n k` |

The exposition uses an inner product to write `y_r`.  Lean uses the
basis-free equivalent: `r` is a projective covector and `y_r(W)=1` exactly
when `W` lies in its kernel.  On a coordinate space, the standard dot product
identifies projective points with projective covectors.

## Main definitions

The following blocks give the complete mathematical content of the
declarations, with surrounding namespace/typeclass context omitted and
presentation normalized slightly for readability.  The linked source files
are authoritative.

The Grassmannian, projective points, point coordinates, Booleanity, and degree
one are defined in [`Basic.lean`](GrassmannDegreeOne/Basic.lean):

```lean
def Grassmannian (k : ℕ) :=
  {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k}

abbrev Point := Projectivization 𝔽 V

def memSubspace (p : Point 𝔽 V) (W : Submodule 𝔽 V) : Prop :=
  p.submodule ≤ W

noncomputable def pointIndicator {k : ℕ} (p : Point 𝔽 V)
    (W : Grassmannian 𝔽 V k) : ℝ :=
  if memSubspace 𝔽 V p W.1 then 1 else 0

def IsBoolean {k : ℕ} (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∀ W, f W = 0 ∨ f W = 1

def HasDegreeOne [Fintype (Point 𝔽 V)] {k : ℕ}
    (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∃ c : Point 𝔽 V → ℝ,
    ∀ W, f W = ∑ p, c p * pointIndicator 𝔽 V p W
```

The eight trivial forms from Definition 1.1 are represented in
[`Restriction.lean`](GrassmannDegreeOne/Restriction.lean):

```lean
abbrev Covector := Projectivization 𝔽 (Module.Dual 𝔽 V)

def Incident (p : Point 𝔽 V) (r : Covector 𝔽 V) : Prop :=
  p.submodule ≤ r.submodule.dualCoannihilator

noncomputable def hyperplaneIndicator {k : ℕ} (r : Covector 𝔽 V)
    (W : Grassmannian 𝔽 V k) : ℝ :=
  if W.1 ≤ r.submodule.dualCoannihilator then 1 else 0

inductive TrivialForm (k : ℕ) where
  | zero
  | one
  | point (p : Point 𝔽 V)
  | pointComplement (p : Point 𝔽 V)
  | hyperplane (r : Covector 𝔽 V)
  | hyperplaneComplement (r : Covector 𝔽 V)
  | pointHyperplane (p : Point 𝔽 V) (r : Covector 𝔽 V)
      (nonincident : ¬ Incident 𝔽 V p r)
  | pointHyperplaneComplement (p : Point 𝔽 V) (r : Covector 𝔽 V)
      (nonincident : ¬ Incident 𝔽 V p r)

noncomputable def TrivialForm.eval {k : ℕ} :
    TrivialForm 𝔽 V k → Grassmannian 𝔽 V k → ℝ
  | .zero => fun _ => 0
  | .one => fun _ => 1
  | .point p => pointIndicator 𝔽 V p
  | .pointComplement p => fun W => 1 - pointIndicator 𝔽 V p W
  | .hyperplane r => hyperplaneIndicator 𝔽 V r
  | .hyperplaneComplement r => fun W => 1 - hyperplaneIndicator 𝔽 V r W
  | .pointHyperplane p r _ =>
      fun W => pointIndicator 𝔽 V p W + hyperplaneIndicator 𝔽 V r W
  | .pointHyperplaneComplement p r _ =>
      fun W => 1 - pointIndicator 𝔽 V p W - hyperplaneIndicator 𝔽 V r W

def IsTrivial {k : ℕ} (f : Grassmannian 𝔽 V k → ℝ) : Prop :=
  ∃ t : TrivialForm 𝔽 V k, f = t.eval

def IsDOT [Fintype (Point 𝔽 V)] (k : ℕ) : Prop :=
  ∀ f : Grassmannian 𝔽 V k → ℝ,
    IsBoolean 𝔽 V f → HasDegreeOne 𝔽 V f → IsTrivial 𝔽 V f
```

Finally, [`MainReduction.lean`](GrassmannDegreeOne/MainReduction.lean) packages
DOT for the coordinate model used in the statement of the main theorem:

```lean
noncomputable def CoordinateDOT (n k : ℕ) : Prop :=
  letI := Fintype.ofFinite (Point K (Fin n → K))
  IsDOT K (Fin n → K) k
```

## Formalization map

Fully qualified names are given so that each declaration can be checked with
`#check` after importing `GrassmannDegreeOne`.

| Result in the exposition | Source file | Lean declaration(s) |
| --- | --- | --- |
| Theorem 1.2 (`thm:main`), eventual DOT over every finite field | [`MainTheorem.lean`](GrassmannDegreeOne/MainTheorem.lean) | `GrassmannDegreeOne.theorem_1_2_coordinate` |
| Explicit nontrivial Boolean degree-one function on `J₃(4,2)` in the Introduction | [`Counterexample.lean`](GrassmannDegreeOne/Counterexample.lean) | `GrassmannDegreeOne.Counterexample.intrinsicValue_hasDegreeOne`, `GrassmannDegreeOne.Counterexample.intrinsicValue_isBoolean`, `GrassmannDegreeOne.Counterexample.intrinsicValue_not_trivial` |
| Proposition 2.1 (`pro:step1`), the four-value coefficient reduction up to complementation | [`CoefficientPolarityNormalization.lean`](GrassmannDegreeOne/CoefficientPolarityNormalization.lean) | `GrassmannDegreeOne.GeneralQ.exists_eventualOrientedGlobalFourValues` |
| Proposition 3.1 (`pro:step2`), four-value coefficients imply triviality on lines | [`CoefficientPlacementTriviality.lean`](GrassmannDegreeOne/CoefficientPlacementTriviality.lean), [`EventualLineDOT.lean`](GrassmannDegreeOne/EventualLineDOT.lean) | `GrassmannDegreeOne.GeneralQ.CoefficientPlacementTriviality.oriented_pointwise_classification_isTrivial`, composed in `GrassmannDegreeOne.GeneralQ.EventualLineDOT.exists_coordinate_lineDOT` |
| Proposition 4.1 (`pro:step3`), restriction propagation | [`ScalarFreeMarkerGluing.lean`](GrassmannDegreeOne/ScalarFreeMarkerGluing.lean) | `GrassmannDegreeOne.coordinateRestrictionStep3_scalarFree` |
| Lemma 4.2 (`lem:DOT-duality`) | [`CoordinateDuality.lean`](GrassmannDegreeOne/CoordinateDuality.lean) | `GrassmannDegreeOne.coordinateDOTDuality` |
| Proposition 5.1 (`pro:F2`), `J₂(4,2)` is DOT | [`BinaryDOTComposition.lean`](GrassmannDegreeOne/BinaryDOTComposition.lean) | `GrassmannDegreeOne.Binary.dot` |
| Theorem 1.2 for `q=2`, with the optimal bound `N(2)=4`, obtained from Proposition 5.1 | [`BinaryMainTheorem.lean`](GrassmannDegreeOne/BinaryMainTheorem.lean) | `GrassmannDegreeOne.binary_coordinateDOT_of_min_two`, `GrassmannDegreeOne.theorem_1_2_binary_coordinate` |
| Theorem A.1 (`thm:main-johnson`), the Johnson-scheme classification | [`Johnson.lean`](GrassmannDegreeOne/Johnson.lean) | `GrassmannDegreeOne.Johnson.boolean_degreeOne_classification` |
| Proposition B.1 (`pro:ramsey-affine`), affine Ramsey from Hales--Jewett | [`AffineRamsey.lean`](GrassmannDegreeOne/AffineRamsey.lean) | `GrassmannDegreeOne.affineRamsey` |
| Lemma B.4 (`lem:ramsey-projective-helper`), the ordered-layer construction | [`ProjectiveRamseyFromAffine.lean`](GrassmannDegreeOne/ProjectiveRamseyFromAffine.lean) | `GrassmannDegreeOne.ProjectiveRamseyFromAffine.layeredStatement` |
| Proposition B.3 (`pro:ramsey-projective`), projective Ramsey | [`ProjectiveRamseyPigeonhole.lean`](GrassmannDegreeOne/ProjectiveRamseyPigeonhole.lean) | `GrassmannDegreeOne.ProjectiveRamseyFromAffine.projectiveRamsey` |

The paper's intermediate coefficient-quantization, homogeneous-reference,
affine-isolation, line-pattern, restriction-table, marker-uniqueness, and
connectivity arguments are also formalized.  The modules in the table are the
best entry points; their imports expose the smaller components used in each
composition.

## Exact headline statements

### Theorem 1.2

The statement extracted from [`MainTheorem.lean`](GrassmannDegreeOne/MainTheorem.lean)
is:

```lean
theorem theorem_1_2_coordinate :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT K n k
```

Here `K` is an arbitrary type with `[Field K] [Finite K]`.  Thus this is the
coordinate-space form of the exposition's theorem for every prime power.

### The `J₃(4,2)` counterexample

[`Counterexample.lean`](GrassmannDegreeOne/Counterexample.lean) defines the
coefficient function from the Introduction and its induced Grassmannian
function `intrinsicValue`, then proves all three required properties:

```lean
def quad (v : Vec) : F3 :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2

def coefficientOfQuad (q : F3) : ℚ :=
  if q = 0 then 1 / 2
  else if q = 1 then 1 / 6
  else -1 / 6

def intrinsicValue (W : Grassmannian F3 Vec 2) : ℝ :=
  ∑ p : Point F3 Vec,
    projectiveCoefficientReal p * pointIndicator F3 Vec p W

theorem intrinsicValue_hasDegreeOne :
    HasDegreeOne F3 Vec intrinsicValue

theorem intrinsicValue_isBoolean :
    IsBoolean F3 Vec intrinsicValue

theorem intrinsicValue_not_trivial :
    ¬ IntrinsicIsTrivial intrinsicValue
```

The executable finite calculation is isolated in
[`CounterexampleFinite.lean`](GrassmannDegreeOne/CounterexampleFinite.lean);
`Counterexample.lean` transports it to the intrinsic Grassmannian and
projective-point definitions.

### Proposition 5.1 and its consequence

The specialized proposition in
[`BinaryDOTComposition.lean`](GrassmannDegreeOne/BinaryDOTComposition.lean) is:

```lean
theorem GrassmannDegreeOne.Binary.dot : GrassmannDegreeOne.Binary.DOT
```

where `Binary.DOT` expands to the assertion that every Boolean degree-one
function on `Grassmannian (ZMod 2) (Fin 4 → ZMod 2) 2` is one of the eight
trivial forms.  [`BinaryMainTheorem.lean`](GrassmannDegreeOne/BinaryMainTheorem.lean)
combines this proposition with unconditional restriction Step 3 and coordinate
duality to give:

```lean
theorem binary_coordinateDOT_of_min_two {n k : ℕ}
    (hrange : 2 ≤ min k (n - k)) :
    CoordinateDOT (ZMod 2) n k

theorem theorem_1_2_binary_coordinate :
    ∀ n k : ℕ, 4 ≤ n → 2 ≤ min k (n - k) →
      CoordinateDOT (ZMod 2) n k
```

The first formulation is slightly stronger syntactically: its range assumption
already implies `4 ≤ n`.  The second displays the sharp value
`N(2)=4` in exactly the format of Theorem 1.2.

### Theorem A.1

The statement extracted from [`Johnson.lean`](GrassmannDegreeOne/Johnson.lean)
is:

```lean
theorem boolean_degreeOne_classification {n k : ℕ}
    (hk : 2 ≤ k) (hcodim : k + 2 ≤ n) (f : Scheme n k → ℝ)
    (hbool : IsBoolean f) (hdeg : HasDegreeOne f) : IsTrivial f
```

### Ramsey theorems

The affine theorem extracted from
[`AffineRamsey.lean`](GrassmannDegreeOne/AffineRamsey.lean) is:

```lean
theorem affineRamsey
    (𝔽 κ : Type*) [Field 𝔽] [Finite 𝔽] [Finite κ] (r : ℕ) :
    ∃ n : ℕ, ∀ C : (Fin n → 𝔽) → κ,
      ∃ A : AffineSubspace 𝔽 (Fin n → 𝔽),
        Module.finrank 𝔽 A.direction = r ∧
          ∃ c : κ, ∀ y, y ∈ A → C y = c
```

The projective theorem is packaged in
[`ProjectiveRamsey.lean`](GrassmannDegreeOne/ProjectiveRamsey.lean) as:

```lean
def ProjectiveRamsey.HasMonochromaticSubspace {n r m : ℕ}
    (color : Projectivization 𝔽 (Fin n → 𝔽) → Fin r) : Prop :=
  ∃ W : Submodule 𝔽 (Fin n → 𝔽),
    Module.finrank 𝔽 W = m ∧
      ∃ a : Fin r, ∀ p : Projectivization 𝔽 (Fin n → 𝔽),
        p.submodule ≤ W → color p = a

def ProjectiveRamsey.Statement : Prop :=
  ∀ (r m : ℕ), 0 < r →
    ∃ n : ℕ,
      ∀ color : Projectivization 𝔽 (Fin n → 𝔽) → Fin r,
        HasMonochromaticSubspace 𝔽 (m := m) color
```

and proved from affine Ramsey in
[`ProjectiveRamseyFromAffine.lean`](GrassmannDegreeOne/ProjectiveRamseyFromAffine.lean)
and [`ProjectiveRamseyPigeonhole.lean`](GrassmannDegreeOne/ProjectiveRamseyPigeonhole.lean):

```lean
theorem ProjectiveRamseyFromAffine.projectiveRamsey :
    ProjectiveRamsey.Statement 𝔽
```

## Proof architecture

The main theorem is assembled as follows:

1. Projective-plane incidence inversion gives a finite coefficient palette.
2. Projective Ramsey supplies a large homogeneous reference subspace.
3. Iterated affine Ramsey isolates every coefficient and yields the four-value
   palette, up to Boolean complementation (Proposition 2.1).
4. Projective line and plane geometry classify all four-value placements and
   prove eventual DOT for `J_q(n,2)` (Proposition 3.1).
5. Scalar-free point-marker and covector-kernel gluing proves restriction
   propagation (Proposition 4.1).
6. Grassmannian duality and a numerical reduction propagate the line theorem
   to all `k` with `min(k,n-k) ≥ 2`, proving Theorem 1.2.

The projective Ramsey theorem used in step 2 is itself obtained by iterating
affine Ramsey to construct ordered monochromatic layers and then applying the
pigeonhole principle.

## Checking the formalization

The project uses Lean 4 and mathlib.

```sh
lake exe cache get
lake build
```

For development on a low-memory machine, check a single module with one Lean
worker and a 2 GiB memory ceiling:

```sh
scripts/check-module.sh GrassmannDegreeOne/MainTheorem.lean
```

The root library and all results listed above are compiler-verified without
`sorry`, `admit`, or additional axioms.  Finite certificates are kept in
separate modules so they can be cached instead of recomputed while editing the
intrinsic geometric arguments.
