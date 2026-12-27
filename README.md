# Vacuum null cones and weak cosmic censorship

This branch contains two AI-generated research drafts with different data topologies and different review histories.

## Current construction

[Full manuscript](manuscripts/multiscale.pdf) · [Theorem MS](research/multiscale/MS-theorem.md) · [Dependency list](research/multiscale/DEPENDENCIES.md) · [LaTeX](manuscripts/multiscale.tex) · [Review materials](audit/multiscale)

The new proposal repairs a punctured spatial ball. It compares whole marked characteristic cones with a global integral of squared shear weighted by affine distance, uniformly in direction, and controls the limiting area slope. The reference is a specified small axial subfamily of the geometric twisted construction with a fixed outgoing continuation. Only the limiting punctured data are compared by exact Cauchy uniqueness. The proposed complete-end argument uses a separate future evolution for each repair. This manuscript is under review. The earlier verdict does not cover the construction here.

## Earlier construction

The [frozen referee report](audit/4453d31/executive.md) pertains to the 47-page weak characteristic approximation paper at 4453d31, subject to its stated qualifications. That approach uses distant gravitational pulses and an exact Schwarzschild exterior. Later clarifications are recorded separately.

[Working paper (PDF)](manuscripts/bridge.pdf) · [LaTeX source](manuscripts/bridge.tex) · [Proof status](STATUS.md) · [References](references/README.md) · [Internal reviews](audit/README.md)

The proposed approximations control the conformal metric uniformly and the marked affine mixed shear uniformly and in integrated absolute value, with stronger variants in the paper. They can have a complete future null infinity, an event horizon, and future trapped surfaces. The construction allows the final area slope to collapse. The familiar weighted quadratic shear control fails quantitatively. The fixed final mass version drops the unweighted pointwise shear bound. A separate spacelike construction uses compact convergence.

This does **not** establish generic weak cosmic censorship, stability or instability of the local singular dynamics at fixed asymptotic scales, or a theorem about smooth Cauchy representatives of the original low-regularity characteristic data. See the [scope](foundations/scope.md) before interpreting the claims.

## Reproduction

* Use `make multiscale` for the current manuscript and `make paper` for the earlier one. These use TeX Live, Latin Modern and latexmk. The current build also uses Python 3 to assemble the proof sections.
* Run `make experiments` with Python 3, SymPy, NumPy and SciPy. See [experiment notes](experiments/README.md).
* See [formalization](formalization/README.md) for Lean 4.19.0 and Mathlib. The compiled algebraic lemmas cover only part of the proof.

Subdirectories under [research](research) contain exploratory notes from three separate programs. Their claims have separate hypotheses, levels of verification and dependency lists. The paper takes precedence over earlier notes. Authorship and process are recorded in [PROVENANCE.md](PROVENANCE.md).
