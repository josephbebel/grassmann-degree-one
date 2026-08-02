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

## Building

```sh
lake exe cache get
lake build
```
