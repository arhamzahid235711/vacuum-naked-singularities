# Checked intermediate statements

* ALG-01. For every real spectral parameter n ≥ 6, the HZ scalar/electric 2 × 2 determinant equals −n(n−2)−3 and the pair has a unique solution. The two single-component multipliers have explicit quadratic lower bounds. Lean proofs in [Horizon.lean](../../formalization/Horizon.lean).
* ALG-02. For n ≥ 6 and 1 ≤ j ≤ 5 the absolute late factors have quadratic lower bounds. At n=6, j=6 the magnetic factor vanishes. Lean proofs in the same file. These statements concern the proposed modal formula.
* ALG-03. Given a positive integer j and the signed recurrence in terminal_growth, the signed output is bounded below by (n/j²)^j. The Lean proof uses the coefficient lower bound and an induction on the recurrence. Its hypothesis contains the recurrence, whose geometric derivation is in TJ.
* ALG-04. The direct radial substitution and an independent exterior conversion reduce to the same polynomial differential identity. Exact computer algebra in [verify_transport.py](../../experiments/verify_transport.py) checks the substitutions. This is not a formalization of curvature or the linearized Einstein equations.

Every result here is intermediate. No machine verification of the full paper is claimed.
