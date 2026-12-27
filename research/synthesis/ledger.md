# Program ledger

The main proof graph is in [STATUS](../../STATUS.md). The following separate notes retain earlier work, including exploratory approaches. Base hypotheses and formulas are given at the numbered headings in each linked file. Unless reported there as a conditional result or an unresolved argument, a proof is proposed within the note and awaits independent audit. No exploratory assertion becomes an input to the main paper by being listed here.

## Singular PDE

* [SP-000](../singular-pde/SP-000-sources.md) is a source audit.
* [SP-001–003](../singular-pde/SP-001-data.md) take the stated vacuum traces as input. The flow bound uses SP-001. The shear prescription uses SP-001–002.
* [SP-004–005](../singular-pde/SP-004-strip.md) use SP-001–003 to propose a scaled system and formal approximation on a shrinking rectangle. [SP-006–008](../singular-pde/SP-006-energy.md) successively propose an energy estimate, continuation and a local trapping conclusion under those hypotheses. These require a separate full analytical audit. They have no role in the exterior construction.
* [SP-009–010](../singular-pde/SP-009-geometry.md) depend on the stated terminal bounds of SP-006–008. [SP-011–012](../singular-pde/SP-011-generic.md) rely on fixed-scale stability and that local program, with a separate relative data space. All four are exploratory conditional arguments.
* [SP-020](../singular-pde/SP-020-strong-notes.md) records the open strong-topology direction. [SP-021–025](../singular-pde/SP-021-endpoint-mass.md) study angular oscillations on round ends. The constraint calculations proceed in that order. The trapped cuts in the model are past trapped. No claim of future completeness follows.

## Focusing

* [GF-001–005](../gravitational-focusing/null-barriers.md) derive the marginal equation, variational criteria, motion, strict stability and a conditional application using an earlier trapping manuscript. Each successive step uses the prior geometry. [GF-006](../gravitational-focusing/strong-topology.md) is a conditional outgoing regularity extension under that local input.
* [GF-007–012](../gravitational-focusing/matched-pulse.md) start from the indicated characteristic pulse and the explicitly named input W. The shear and expansion comparisons precede the stability and tube conclusions. GF-012 records the outstanding PDE input. Conditional throughout where W is required.
* [GF-020–024](../gravitational-focusing/schwarzschild-gluing.md) derive the horizon linearization, cut and harmonic inverse, identify its limitations, and apply the implicit function theorem. [GF-025–029](../gravitational-focusing/nonlinear-horizon.md) build the optical second variation and angular controls leading to a matching proposal, using the preceding inverse. These notes support the internal check of HZ, OP and BR. Sign choices for target versus residual may differ.
* [GF-040–045](../gravitational-focusing/vertex-topology.md) give an independent train estimate for SC and SL under VC. [GF-050–058](../gravitational-focusing/fixed-scale.md) present the alternative optical construction. GF-051–054 proceed from a round expanding tail through the scalar history, one-form identity, vacuum cells and local inversion. GF-055 assumes the later gluing and realization of the main paper. GF-056 records an obstruction, GF-057 sources and GF-058 stronger norms.

## Causality

* [GC-001](../global-causality/GC-001-uniqueness.md) proposes fixed-gauge uniqueness assuming high angular bounds on a rectangle. It is not used for maximality.
* [GC-002](../global-causality/GC-002-schwarzschild.md) and [GC-003](../global-causality/GC-003-vertex.md) analyze escaping rays and the vertex variation for a prescribed Schwarzschild attachment. [GC-004](../global-causality/GC-004-cap.md) gives a local cap under a matched-jet hypothesis. [GC-005](../global-causality/GC-005.md) assembles these inputs conditional on characteristic matching.
* [GC-006](../global-causality/GC-006.md) is the preliminary maximality sketch. The [expanded version](../global-causality/GC-006-rigorous.md) is a separate proposed argument using a common collar. The main text uses a spacelike Cauchy graph and the regularity specified there. [GC-007](../../audit/GC-007-horizon-audit.md) checks the horizon extension under VC and MG.

## Continuation from 4453d31

* [SP-026–028](../singular-pde/SP-026-white-horizon.md) give a mixed geometry identity, a white-horizon obstruction and a linear comparison. The first uses the displayed luminosity-gauge optical equations. The others have independent model hypotheses.
* [GF-060–064](../gravitational-focusing/GF-060-preliminary.md) give the independent positive-slope obstruction and a high-frequency model. GF-062 and GF-064 use GF-061, GF-063 is only a proposal.
* [MS-0](../multiscale/roadmap.md) is a program, not a theorem. The first step [MS-1](../multiscale/MS-1-repair.md) is a separate proposed Euclidean perturbative solution of the constraint problem on a punctured ball with scale-uniform small norms. The hypotheses for the original data and the evolution estimates require independent work.
