# Scope and snapshots for the emitted-cone review

[The report](referee.md) is a conditional review of the particular component versions it lists. It predates the integrated theorem. The version with the overlap fix, the complete stationary lift and the complete axial inverse are preserved byte for byte in research commit `42172ad`. The remaining earlier drafts of those calculations read by this reviewer can be inspected with the diffs alongside this file.

From the repository root, for example, to recover the earlier draft marked “newer” in the report, run

```sh
git show 42172ad:research/multiscale/GC-027-fixed-seed.md > /tmp/gc027-at-review.md
patch -s -o - /tmp/gc027-at-review.md audit/multiscale/emitted/newer/GC-027-fixed-seed.diff | sha256sum
```

Each diff applies directly to its corresponding full file in that commit, not to the preceding diff. The primary, ancillary and check files are the reviewer's own working manifests. For earlier auxiliary notes a digest labels the reviewer's copy. An earlier or partial source draft is never a substitute for the final comparison at a fixed version.

