# Scope of the internal reviews

Two AI reviewers worked against [75bcb67](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/75bcb67fe7690069be0a47cf6e350a7707d469ac). Their reports concern selected statements and their use in the paper. They confer no verdict on the whole paper, earlier reports, subsequent changes, the remaining geometric inputs or a submission.

* [Fixed point and spectral domains](fixed.md). The reviewer working on the causal argument checked the fixed-point code written by the cap researcher. The [file hashes](fixed.sha256), [module order](fixed-build.txt) and [selected model axioms](model.txt) concern this frozen check. The [test model](../../../formalization/Vacuum/Fixed/Model.lean) is now part of the library, with the axiom printing replaced by the project-wide audit. The heading in Closure has been corrected. [CurlRadius](../../../formalization/Vacuum/Fixed/CurlRadius.lean) supplies the change of radius identified in the report.
* [Band and Clock](band.md). The cap researcher checked the parent agent's moving-cut arguments and identified a geometric hypothesis stronger than the available boundary condition. See the [subsequent scalar argument](../../derivations/scalar-constraint.md) and [intrinsic affine trace](../../../formalization/Vacuum/Band/Intrinsic.lean). These are later changes and require their own review.

The frozen hashes can be checked after extracting the named commit in a clean directory. The model and the later patches are checked by the ordinary project build.
