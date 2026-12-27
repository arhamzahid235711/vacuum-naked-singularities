# Independent checks of three implications

Three AI researchers checked parts of the [same frozen tree](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/35af9580f27e8a60fa66169996efaf0a2c3442d4). Each reviewed work implemented by a different researcher. These are internal statement audits with the test cases described below. Their conclusions concern this revision alone.

* [Angular prescriptions](angles.md) checks the two solution assertions, the analytic inputs they retain and the estimates on the metric. The [rebuild](build.txt), [test output](check.txt) and [source hashes](frozen.sha256) retain the original bytes. The log files have been renamed from .log to .txt. Check the hashes in the frozen checkout's formalization directory. The five [test modules](../../../formalization/Vacuum/Checks/) now use library-qualified imports and omit the diagnostic print commands. The test proves separation of the two prescriptions on a specific family of arrays. It gives no vacuum spacetime.
* [Crossing](crossing.md) checks the metric and launch assumptions, orientation and regularity losses in the local optical result. Its flat consistency test is a plane congruence.
* [Comparison](comparison.md) examines the strict-side spacelike restart and the two marked embedding results. It includes an explicit flat joined geometry and identifies where prior agreement of the marked germ enters.

The extension to both endpoints, the subsequent collar construction and later versions of the manuscript require their own checks.
