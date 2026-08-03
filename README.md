# Boolean degree-one functions on Grassmann schemes

A Lean 4 formalization of the main results in *Boolean degree one functions on
the Grassmann scheme*.

The intended scope includes:

- the classification for the Johnson scheme;
- the explicit nontrivial Boolean degree-one function on `J₃(4,2)`;
- degree-one triviality of `J₂(4,2)` and its propagation to all admissible
  binary Grassmann schemes;
- the general large-dimension theorem, including its Ramsey-theoretic inputs.

The project uses Lean 4 and mathlib.

## Formalization status

The root library currently exposes compiler-verified formalizations of:

- the Johnson-scheme classification (Theorem A.1);
- affine Ramsey from multidimensional Hales--Jewett;
- transport of affine Ramsey into arbitrary sufficiently large
  finite-dimensional reference spaces;
- compatible finite iteration of affine Ramsey across a prescribed list of
  nonzero scalar layers;
- coefficient-palette instantiation of that iteration, producing homogeneous
  layers for every nonzero field scalar;
- the final affine zero-layer refinement, yielding both homogeneity clauses
  used by the paper's coefficient-isolation argument;
- projective-point Ramsey via a layered affine construction and pigeonhole;
- the intrinsic nontrivial Boolean degree-one function on `J₃(4,2)`;
- Proposition 5.1: degree-one triviality of `J₂(4,2)`, including intrinsic
  binary charts, coefficient transport, plane-type propagation, the global
  counting exclusion, and `C₊`/`C₋` propagation;
- the coordinate bridge from Proposition 5.1 to the general definition and
  the unconditional implication for all admissible binary parameters via
  restriction Step 3 and DOT duality;
- restriction/complementation infrastructure, uniqueness of trivial-form
  polarity, the complete eight-form restriction table, common-intersection
  transport, coherent intrinsic markers, and stable-range edge-polarity
  propagation;
- annihilator Grassmannian duality, the double-dual geometry identity, and
  transport of all eight trivial forms;
- finite-projective point/hyperplane counts and unconditional coordinate DOT
  duality;
- projective-plane incidence design laws, explicit inversion of the incidence
  matrix, coefficient quantization, global transport to one fixed plane
  palette, and the projective-Ramsey homogeneous-subspace step;
- classification of the common coefficient on a homogeneous reference
  subspace of any prescribed dimension as `0` or `1/(q+1)`;
- exact support counts for all eight trivial forms on codimension-one
  Grassmannians, and the resulting boundary-polarity uniqueness for `k ≥ 2`;
  and
- connectivity of the Grassmann graph and the two induced graphs used for
  restriction propagation;
- ambient extension of local covectors and marker propagation across the
  fixed-point and nonvanishing graphs; and
- exact local functional families, and projective covector families with
  coherent scales, glue to one ambient functional/covector, with generic
  graph-cocycle normalization and concrete adjacent-ratio extraction; the
  final scalar-free implementation glues local covector kernels instead and
  yields unconditional coordinate restriction Step 3; and
- the finite-field boundary input and scalar-free ambient marker gluing that
  together prove coordinate restriction Step 3 unconditionally; and
- the complete four-value coefficient isolation and global line/plane type
  propagation pipeline;
- the reflected-palette coprimality and endpoint argument, reducing line
  no-mixing to Boolean rational line sums, including the cleared-denominator
  finite-sum calculation; and
- projective-point indicator injectivity and same-polarity marker uniqueness
  for pure point and pure complemented-point presentations;
- projective-covector indicator injectivity and covector recovery for mixed
  forms, together with the basis-exchange argument recovering both mixed-form
  parameters unconditionally in the stable range; and
- full same-polarity uniqueness of both canonical point and covector markers
  across all trivial-form constructor pairs, including preservation of a
  present marker under restriction, and the complete adjacent-container edge
  law for point markers; and
- the Step 2 reduction from the six line patterns to a zero/one projective
  locus of codimension at most one, including unconditional proofs of the
  projective realization and codimension principles; and
- an explicit affine-plus-infinity chart and incidence-sum decomposition for
  every projective line presented by two independent vectors; and
- the complete one-line arithmetic handoff from the `r = 1` affine Ramsey
  chart to an `AffineFlatIsolationWitness`, assuming the homogeneous
  reference subspace has zero coefficients; and
- the full prescribed-target affine isolation construction, deriving
  cross-layer uniformity from Boolean line sums rather than assuming it; and
- a dimension-only global four-value theorem in the zero-reference branch,
  with the initial Ramsey chart and transverse direction constructed from the
  reference-space rank bound, plus Boolean-complement normalization covering
  the nonzero homogeneous-reference branch; and
- an unconditional eventual oriented-four-value theorem for Boolean
  degree-one line functions, with the homogeneous reference space and all
  Ramsey bounds constructed internally; and
- the post-four-value reflected-orientation dichotomy with an unconditional
  top-or-hyperplane description of the zero/one coefficient locus; and
- pointwise four-value line certificates, including complete classification
  of the top-locus case as the zero vector or a single point delta, and exact
  inside/outside value restrictions in the hyperplane-locus case; and
- the unconditional global hyperplane-locus classification in ambient rank
  at least three: zero on the hyperplane and `1/q` outside, with at most one
  exceptional outside coefficient `-(q-1)/q`; and
- the complete coefficient-placement-to-trivial-form endpoint, including
  rational-to-real expansion identities and Boolean complementation, reducing
  to a warning-free coordinate line-DOT base theorem in dimension at least
  four; and
- reduction of propagated-point reconstruction to the fixed-point mixed
  constructor case, with pure and mixed branches completed and combined into
  the unconditional point-bearing marker-gluing law; and
- the unconditional coordinate form of Theorem 1.2, combining eventual
  line-DOT, scalar-free restriction Step 3, Grassmann duality, and the final
  numerical reduction.

All theorem targets in the stated scope are now compiler-verified without
axioms or placeholders.

## Building

```sh
lake exe cache get
lake build
```

For low-memory local development, check one module at a time with one Lean
worker and a hard 2 GiB memory ceiling:

```sh
scripts/check-module.sh GrassmannDegreeOne/Johnson.lean
```

The finite certificates are kept in separate modules so they can be cached and
need not be reevaluated while editing the intrinsic geometric arguments.
