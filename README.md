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
- projective-point Ramsey via a layered affine construction and pigeonhole;
- the intrinsic nontrivial Boolean degree-one function on `J₃(4,2)`;
- Proposition 5.1: degree-one triviality of `J₂(4,2)`, including intrinsic
  binary charts, coefficient transport, plane-type propagation, the global
  counting exclusion, and `C₊`/`C₋` propagation;
- the coordinate bridge from Proposition 5.1 to the general definition and
  the arithmetic implication for all binary parameters, conditional only on
  restriction Step 3 and DOT duality;
- restriction/complementation infrastructure, uniqueness of trivial-form
  polarity, and common-intersection transport interfaces;
- annihilator Grassmannian duality, the double-dual geometry identity, and
  transport of all eight trivial forms; and
- connectivity of the Grassmann graph and the two induced graphs used for
  restriction propagation.

The remaining main-theorem work is concentrated in three explicit places:

- the finite-projective coordinate count showing that hyperplane indicators
  are point-degree-one (completing DOT duality);
- instantiating the right-hand common-intersection transport and reconstructing
  the global markers in restriction Step 3; and
- formalizing the coefficient-quantization/Ramsey argument and the subsequent
  line/plane classification for the large-dimension base case `J_q(n,2)`.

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
