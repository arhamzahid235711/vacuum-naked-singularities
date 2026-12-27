# Reproduction and integrity checks

The [tool versions](1e077bc/versions.txt) identify the manuscript and verification snapshot. A separate checkout fetched both branches and tags from GitHub after the initial push. A clean export of that checkout ran `make -j3 verify` with Lean 4.19.0 on PATH and MATHLIB_DIR set to a local checkout of Mathlib v4.19.0 with compiled dependencies. Both manuscripts built. The regenerated manuscript body and the two extracted layout texts matched the uploaded versions byte for byte. The PDF can acquire different build timestamps or document IDs. The log includes ordinary first-pass unresolved references. The [last MS pass](1e077bc/local/multiscale.log) and [last earlier-paper pass](1e077bc/local/bridge.log) record the resolved state.

* [Clean build](1e077bc/clean-build.log), [Lean output](1e077bc/local/lean-ms.log), [experiment log](1e077bc/local/verification.txt), [plane wave and frame checks](1e077bc/local/verify_ms.log), [PDF text hashes](1e077bc/paper-text.sha256).
* [Three baseline audit scripts and reference output](../audit/4453d31) were run separately. Their outputs in this directory matched. The [higher matching calculations](../research/global-causality/higher) and [preliminary adversarial calculations](../archive/workspaces/gravitational-focusing/reviewGC89) are exploratory. All four latter outputs agreed with their recorded logs. The independent review of the higher-order programme was interrupted for the multiscale assignment.
* [Teukolsky recurrence scratch calculation](../archive/workspaces/sources/teuk.py) and [output](1e077bc/teuk.txt) are preserved separately. No argument relies on these results by themselves.

Check integrity before rebuilding. Use a complete checkout with the checkpoint tags.

```sh
git fsck --full
python3 verification/manifest.py
sha256sum --check --quiet verification/files.sha256
python3 archive/check.py
(cd audit/multiscale/71449ec && sha256sum --check reports.sha256)
```

With the dependencies described in [the main README](../README.md), run

```sh
make verify
for file in audit/4453d31/check_*.py research/global-causality/higher/*.py \
    archive/workspaces/gravitational-focusing/reviewGC89/verify_*.py \
    archive/workspaces/sources/teuk.py
do
    python3 "$file" || exit 1
done
for paper in bridge multiscale
do
    pdftotext -layout "manuscripts/$paper.pdf" "build/$paper.txt"
done
(cd build && sha256sum --check ../verification/1e077bc/paper-text.sha256)
```

The last comparison applies to the papers at `1e077bc` and requires compatible Poppler and TeX versions. For a later revised paper use its own recorded hashes. For historical script workspaces see [the archive](../archive/README.md). The arithmetic and convergence checks provide no independent proof of spacetime existence, identification or completeness.

To update the integrity list as a maintainer, stage the intended files and run `python3 verification/manifest.py --record`, then stage `verification/files.sha256`. The manifest covers indexed bytes, with a separate command to check worktree bytes. This avoids including untracked files or incidental changes to PDFs.

## Updated MS assembly

The [checks on f97a898](f97a898/README.md) cover the revised 191-page manuscript. See the [three Lean modules](f97a898/lean.log), [signed-front calculation](f97a898/signed-front.log), [frame and interface checks](f97a898/interface.log) and [targeted GitHub readback](f97a898/github-files.txt).

## GitHub comparison

[Recorded verification of 3164529](github-3164529.txt) checked both public branch heads, every checkpoint up to that commit, the mode, object ID and size of all 503 files in GitHub's recursive tree and 30 actual file payloads read via GitHub's blob API. These include the PDF and every TeX include, Lean modules and configurations, referee reports and the theorem and dependency list. A second checkout also verified every tracked checksum against the independently fetched files. To compare the current local commit to the live heads using Git and the authenticated GitHub CLI, run `python3 verification/github.py --contents`. This reads the repository without pushing. The head checks intentionally fail for an older checkout after new research commits have been pushed.

## Full marked cone

[The marked comparison checks](marked/README.md) cover the 200-page revision and its direct predecessors. They include the [four Lean modules](marked/lean.log), the [ten experiments](marked/experiments.log), the exact manuscript hashes, and separate direct readbacks from GitHub. The research branch has moved beyond the archived main-branch snapshot. The old two-head test above is specific to its archive checkpoint.
