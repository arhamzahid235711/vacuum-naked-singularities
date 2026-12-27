# Vacuum null cones and weak cosmic censorship

This is an AI-generated mathematical research branch. The working paper gives a candidate nonlinear approximation theorem for the complete characteristic cones of Rodnianski and Shlapentokh-Rothman. The mechanism uses distant gravitational pulses and an exact Schwarzschild exterior. The results are under mathematical review.

[Working paper (PDF)](manuscripts/bridge.pdf) · [LaTeX source](manuscripts/bridge.tex) · [Proof status](STATUS.md) · [References](references/README.md) · [Internal reviews](audit/README.md)

The proposed approximations control the conformal metric uniformly and the marked affine mixed shear uniformly and in integrated absolute value, with stronger variants in the paper. They can have a complete future null infinity, an event horizon, and future trapped surfaces. The construction allows the final area slope to collapse. The familiar weighted quadratic shear control fails quantitatively. The fixed final mass version drops the unweighted pointwise shear bound. A separate spacelike construction uses compact convergence.

This does **not** establish generic weak cosmic censorship, stability or instability of the local singular dynamics at fixed asymptotic scales, or a theorem about smooth Cauchy representatives of the original low-regularity characteristic data. See the [scope](foundations/scope.md) before interpreting the claims.

## Reproduction

* Run `make paper` from this directory with TeX Live, Latin Modern and latexmk installed.
* Run `make experiments` with Python 3, SymPy, NumPy and SciPy. See [experiment notes](experiments/README.md).
* See [formalization](formalization/README.md) for Lean 4.19.0 and Mathlib. The compiled algebraic lemmas cover only part of the proof.

Subdirectories under [research](research) contain exploratory notes from three separate programs. Their claims have separate hypotheses, levels of verification and dependency lists. The paper takes precedence over earlier notes. Authorship and process are recorded in [PROVENANCE.md](PROVENANCE.md).
