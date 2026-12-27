# Reproduction

Run from the root of a clean checkout. Compare a record only to the revision identified in [the progress record](../docs/progress.md). Checks on earlier commits have their original scope.

| Command | Scope |
|---|---|
| `python3 verification/build-paper.py` | Compile the isolated TeX archive and check final log, inclusions, citations and references |
| `make check-paper` | Also require a byte-identical PDF with the [recorded TeX environment](records/paper.txt) |
| `make experiments` | Run the [ten computational checks](experiments/README.md) |
| `make lean` | Build the proof modules and Solution, check the module inventory and transitive axiom sets and run Lean's kernel checker |
| `make kernels` | Also export named declarations and replay their proof closure with Lean, verified Con-Ron and NanoDa |
| `make compare` | Compare the two local statements in isolation with the official sandboxed Lake Comparator |
| `make verify` | Run the PDF identity check, experiments, extended kernel replay and comparison |

Use the [Lean setup instructions](../formalization/README.md), including the cache command. The comparison uses a fresh folder and needs network access for dependencies. A successful command does not certify the manuscript or give the construction of the full spacetime. Output under `build/` is disposable.

## Editing the manuscript

Run `make paper` after editing the source. This updates the PDF and regenerates the [numbered index](../docs/manuscript-index.md). The compiler writes its label file to `build/paper/main.aux`. Each statement in [claims.json](../docs/claims.json) has a SHA-256 fingerprint of the complete environment after collapsing whitespace. If a statement changed, check the mathematical effect, its hypotheses, the named Lean components and downstream claims before accepting the new digest printed by the script. Enter a record even for an item with no mapped components. A change to a proof or an ambient convention requires manual review even if the fingerprint matches.

`make check-paper` checks the compiled numbering, metadata and generated index. Its mutation tests exercise rejection of a stale fingerprint, missing claim, duplicate key, incomplete block and missing or mislocated Lean name. `make lean` checks the actual Lean names and defining modules against the public audit. These tests detect editorial drift. The mathematical correspondence still needs independent review.

## Historical checks

The previous [manifest](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/MANIFEST.md), file hashes, Lean 4.19 checks and two-paper build refer to [the archival tree](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/0c03fd2c651e419574a9b996eeac92c838524e3d/verification). Run those instructions only at that checkpoint in a separate worktree.

~~~sh
git worktree add --detach ../vacuum-archive 0c03fd2c651e419574a9b996eeac92c838524e3d
(cd ../vacuum-archive && sha256sum --check --quiet verification/files.sha256)
~~~
