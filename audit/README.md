# Internal review record

Three actual concurrent research agents were reassigned to separate reviews of the original 1,439-line manuscript in commit `e4552ba`. They were given the draft and review roles without an endorsement of the result. They had participated in the exploratory phase, so these reviews are not blind external peer review.

* [Referee 1](referee1.md) reconstructed the endpoint analysis, including a direct Ricci derivation.
* [Referee 2](referee2.md) tested the assumptions, the horizon recurrence, the vertex and causal claims, and the obstruction to stronger interpretations.
* [Referee 3](referee3.md) reviewed the geometric construction, clocks, cap, escaping congruence and completeness.

The original exterior-continuation argument for TJ was inadequate on its own. The paper now derives the regular radial equation on finite jets in [ricci.tex](../manuscripts/ricci.tex). The original spacelike calculation omitted two terms in the monopole and central value of the total conformal factor. The correction is recorded in [the spacelike review](spacelike-referee.md) and implemented in [spacelike.tex](../manuscripts/spacelike.tex).

Additional notes cover [the regular cone comparison](referee1-GC006.md) and two checks of the causal extension ([first](referee1-horizon.md), [second](GC-007-horizon-audit.md)). The reports record the versions reviewed. The early reports do not certify later sections or revisions. Algebraic verification scripts are in the [experiments](../experiments) directory. The internal reviews are research evidence, not assurance that the proposed results are correct.

## Frozen second baseline

[Report on 4453d31](4453d31/referee3-4453d31.pdf) and [verification material](4453d31/README.md). This is the independent internal 45-page review of the frozen 47-page baseline. Its positive verdict is conditional on the named SR and RSR background theorems, subject to the specific source caveats and minor repairs in the report. It is not a verdict on any multiscale approximation argument, subsequent changes or generic censorship. The [new dependency list](../research/multiscale/DEPENDENCIES.md) records the separate scope of work.


## Multiscale manuscript

[The comparison recheck](multiscale/RECHECK.md) records a new question about the imported spatial maximality proof raised **after** the dated change review. A [proposed direct comparison](multiscale/1e077bc/paired.md) is available for further audit. The change review does not certify this replacement.

| Reviewer and version | Report | Scope |
|---|---|---|
| Uniform evolution, before assembly | [Mixed estimate review](MS-2ag-review.md), [order ledger](multiscale/UE-007-audit.md), [end audit](multiscale/UE-008-end-audit.md) | Regularity, launch, estimates, comparison inputs and conformal continuation on the drafts they identify |
| Independent specialist, before assembly | [Interim assessment](multiscale/independent-0228.md) | Objections to early versions, including the stronger reading of a rough continuation criterion |
| Uniform evolution, first 119 pages | [UE-010](multiscale/UE-010-integrated-audit.md) | Parts I–III, role in IV, and the repaired-cone application |
| Comparison and interface, first 119 pages | [GC-021](multiscale/GC-021-integrated-review.md) | Exterior domain, trace and impulse, positive comparison, reference and maximality checks |
| Independent specialist, 71449ec | [Integrated verdict](multiscale/71449ec/00-verdict.md), [ten sector reports](multiscale/71449ec), [source map](multiscale/71449ec/integrated119/source-lines.tsv) | Conditional technical assessment of the whole first 119-page PDF for the selected small axial family with (F), including all-interior completeness. Excludes broader completions and stronger topologies. |
| Independent specialist, 1e077bc | [Change review](multiscale/1e077bc/addendum-1e077bc.md), [line comparisons](multiscale/1e077bc/diffs.txt) | Checks the revision against 71449ec, including the clock, curvature weights, restart and narrowed optional hypotheses. It identifies the two whitespace differences between the initial review source and commit. |
| Uniform evolution, 1e077bc | [Lift and corner](multiscale/UE-011-lift-corner.md), [last-cut restart](multiscale/UE-012-actual-restart.md) | Commutator weights, data at the new sphere, all-order persistence and lack of a required uniform physical width up to the conformal endpoint |

The dated independent integrated verdict assumes specified external results, including a consistent reading of parts of the SR interior construction. It does not cover [the later reduction of those inputs](../research/multiscale/GC-023-interior-input.md). The two sector reviewers worked on their respective proof components. The third reviewer assessed the combined proof independently. These roles differ from three independent, blinded external reviews.

The [preliminary GC-008/009 checks](../archive/workspaces/gravitational-focusing/reviewGC89/PAUSED.md) ended before a verdict. They concern a different higher-order matching question. The [archived workspace](../archive/README.md) preserves review snapshots, earlier objections, script outputs and raw report versions.

## Review of the reduced SR input

[Independent check of GC-023](multiscale/GC-023/independent.md) with [source hashes](multiscale/GC-023/digest) and [additional files consulted](multiscale/GC-023/digest.material). This is a conditional assessment of a reduction. It records specific concerns about the proof of the external input. It does not certify the stronger construction or the subsequent intrinsic-corner route.

## Full reference and signed estimate

* [Comparison and homogeneity](multiscale/PC/comparison-homogeneity.md) and [signed transport](multiscale/PC/w0.md) examine named intermediate texts, including the role of the limiting Cauchy data.
* [Axial source check](multiscale/axial/axial-source.md) concerns the geometric prescription, source discrepancies and candidate application. [Emitted-cut assessment](multiscale/emitted/referee.md) and [revision key](multiscale/emitted/README.md) identify the fixed-point and angular estimates examined.
* Technical checks by the sector authors cover [MS-6](multiscale/UE-015-MS6-audit.md), [the long overlap](multiscale/UE-017-long-audit.md), [orders](multiscale/UE-018-order-audit.md) and [the complete tail](multiscale/GC-032-long-end.md).
* [Frozen 188-page assembly](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/0bca9175b3a902e4e43025f88b201e438b7eab40) received a [separate internal review](multiscale/0bca917/referee.md). The reviewer found no blocking gap for the two direct constructions at this version, reused earlier checks of unchanged components and identified specific corrections. See the [scope and page checks](multiscale/0bca917/README.md) and the additional [UE-019](multiscale/0bca917/UE-019-frozen.md) and [GC-033](multiscale/0bca917/GC-033-frozen-profile.md) calculations.
## Revisions after the first complete assembly

The sector authors checked the new direct calculations in isolation. The checks cover [UE-020](multiscale/direct/UE-020-clock-r6.md) on the two restarts and the singularity of the marked curvature, [GC-034](multiscale/direct/GC-034-affine-extreme.md) on the curvature lower bound and [GC-035](multiscale/direct/GC-035-r5-range-and-lift.md) on the lapse range and product regularity. The derivation of the actual spherical lapse splitting and the order count of the individual interior test are in [GC-036](multiscale/direct/GC-036-direct-normalization.md) and [UE-021](multiscale/direct/UE-021-gc023-rates.md). These are technical checks by contributors, separate from review of the assembled text.

## Revised assembly

The [191-page draft at f97a898](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/f97a8982c2f4b06cec520f8b6fd9eb58e891e61d) received an [independent internal change review](multiscale/f97a898/referee.md) relative to the 188-page manuscript. The reviewer reported no blocking gap in the changed implications for either fixed prescription and recommended specifying the entire rough cut in the joint curvature divergence statement. [Reproduction and scope](multiscale/f97a898/README.md) includes a page comparison and the source identifiers. All reports are internal AI assessments.

The [14d72e9 addendum](multiscale/f97a898/addendum-14d72e9.md) checks the clarified statement and proof of MS-R6 and their effect on the complete assembly. It reports the same limited verdict with no new blocker. Only pages 7 and 182 changed since f97a898. [Exact manuscript version](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/14d72e99971f52c16c6742ad04685b5928c8f5c4).

## Identification from the marked cone

[Working arguments](multiscale/marked/README.md) include an earlier standalone check. The following are internal change reviews by the same AI referee. Each report specifies the unchanged material on which it relies.

| Frozen MS version | Implications examined |
|---|---|
| [15b38a9](multiscale/15b38a9/referee.md) | First vertex argument and full product comparison for the direct constructions. The supplied-interior extension of the new comparison still needed work. |
| [2b1807f](multiscale/2b1807f/referee.md) | Revised UE-024, new GC-040, and the comparison for either prescribed or supplied data satisfying the individual tests. The report records why the earlier scope issue was resolved. |
| [ed98b84](multiscale/ed98b84/referee.md) | Explicit direct and supplied hypotheses for the mass calculation, angular shift and nonidentity with (F). |
| [a8d79da](multiscale/ed98b84/addendum-a8d79da.md) | Exact [200-page version](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/a8d79daa6deddef71c213dc21c15c21997d53c88). Page 194 specifies the quadratic error of the angular term. The reviewer found no blocking defect and retained the previous scoped assessment. |

The review chain applies to the fixed characteristic problem of [Theorem MS](../research/multiscale/MS-theorem.md). It gives no human verification. [Reproduction notes](../verification/marked/README.md) describe the numerical and formal checks.
