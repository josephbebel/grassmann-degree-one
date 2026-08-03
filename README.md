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
- the finite and symbolic coefficient classification for `J₂(4,2)`;
- restriction/complementation infrastructure; and
- connectivity of the Grassmann graph and the two induced graphs used for
  restriction propagation.

The intrinsic binary chart/coefficient transport and the final compatibility
and uniqueness steps in the restriction proof are under active formalization.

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
