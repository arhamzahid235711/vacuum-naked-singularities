# Scope of the Lean checks

[Horizon.lean](Horizon.lean) checks the HZ two-by-two determinant, an explicit unique solution and spectral lower bounds, the two TJ factors through order five, the degeneracy at order six, the formula for a positive lower bound on the unsigned coefficients, and the signed diagonal-product lower bound for the abstract finite recurrence (terminal_growth). The coefficient formula, PDE derivation, harmonic decomposition, function space estimates, implicit inversions and global geometry remain conventional mathematics. No result here proves the full Einstein statement.

Use the project toolchain Lean 4.19.0. The Mathlib release v4.19.0 is commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With Elan and a network connection run from this directory

```sh
lake update
lake exe cache get
./check.sh
```

With an existing checkout at that commit and its matching cache, set `MATHLIB_DIR` to the checkout and run `./check.sh`. This is the path used for the recorded cloud verification. The file prints the dependencies on foundational axioms for the central algebraic results. There are no custom axioms or proof placeholders.
