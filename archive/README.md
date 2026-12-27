# Research preservation record

This directory freezes material present on 27 December 2026 UTC through the first change review of `1e077bc`. The [current manuscript](../manuscripts/multiscale.pdf), [full TeX](../manuscripts), [theorem](../research/multiscale/MS-theorem.md) and [current status](../STATUS.md) have their own paths. An early draft, failed build, partial review or experimental log here is evidence about its particular version.

## What the manifest covers

* [workspace.tsv](workspace.tsv) indexes 736 files and recovered working variants by original path, byte length, SHA-256 and content location. There are 448 distinct payloads. Identical payloads are stored once or referenced by Git revision. Use a full clone with history. A location with a 40-digit revision followed by a colon is a Git object expression usable with `git show`. The [delivery directory](delivery) holds the original delivered PDFs, three ZIP snapshots, statements, lists, reports and the portable baseline referee bundle.
* [workspaces](workspaces) contains material additional to the integrated repository. It includes the original staged proof fragments, source search scripts and title ledgers, report builds, individual agent calculations, dated snapshots used to check the first integrated manuscript and the preliminary GC-008/009 audit. The workspace table also records files whose canonical copy occurs elsewhere, including all three agents' main reports. [Seven uncommitted working variants](working-variants) recovered from Git objects retain their earlier whitespace and formulas.
* [working-lean](working-lean) stores interactive name probes. The failed lookups in ms-query.log were exploratory. Only the two modules in [formalization](../formalization) are submitted as compiled proofs. [Verification records](../verification) include the clean build from a separate GitHub fetch.
* [excluded.tsv](excluded.tsv) gives file-level reasons for exclusions in the three research workspaces, the manuscript build area and the early typesetting area. The broad exclusions below also cover top-level caches outside these workspaces.

To check every mapped file and optionally recreate a byte-accurate working set, run from the repository root

```sh
python3 archive/check.py
python3 archive/check.py --restore ../rsr-working-copy
```

The second command requires a new directory. The restored files are regular data files. Local symlink chains, previous execution permissions, private environment state and credentials are not reconstructed. Use the repository's documented build commands for current results.

## Historical manuscripts and reviews

| Version | Record |
|---|---|
| [d290c8a](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/d290c8a) | Initial problem and scope |
| [e4552ba](versions/e4552ba/bridge.tex) | Original 1,439-line fragment, [20-page reading copy](versions/e4552ba/render.pdf) and [rendering wrapper](versions/e4552ba/render.tex). The file has no bibliography or document terminator. Run latexmk on render.tex to select scalable fonts, use inline paragraph titles within proofs and terminate the file. Unresolved citations are retained. Both failed attempts and the reading-copy build are logged. |
| [4453d31](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/4453d31/manuscripts) | [Frozen 47-page paper](delivery/baseline-4453d31.pdf) and [conditional technical report](../audit/4453d31/referee3-4453d31.pdf) |
| [c55225f](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/c55225f/manuscripts) | [Clarifications to the earlier paper](delivery/bridge-c55225f.pdf) |
| [798d815](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/798d815) and [ddc8a93](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/ddc8a93) | Initial multiscale arguments and audit archive |
| [a37d24e](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/a37d24e) | First assembled proof notes, [statement](delivery/theorem-a37d24e.md) and [dependencies](delivery/dependencies-a37d24e.md) |
| [71449ec](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/71449ec/manuscripts) | [First 119-page paper](delivery/manuscript-71449ec.pdf) and [version-specific assessment](../audit/multiscale/71449ec/00-verdict.md) |
| [1e077bc](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/checkpoint/1e077bc/manuscripts) | Revised optical conversion, restart and comparison hypotheses. [Separate addendum](../audit/multiscale/1e077bc/addendum-1e077bc.md) |

## Omitted from distribution

The selected public repository was empty before the preservation push. The research branch had nine connected commits and no other local research branch. Each was preserved by SHA with a checkpoint tag. Cloned public literature repositories, downloaded articles, arXiv source archives, third-party AI manuscripts, website captures, raw service responses, search page caches and figures are excluded. [The literature ledger](../references/README.md), [source digests](../audit/multiscale/71449ec/papers/digests) and [checked paper URLs](../audit/4453d31/urls.tsv) identify the relevant sources. The large local literature collection and the Mathlib and Lean installations are external dependencies. The archives do not include tool binaries, package caches, connector setup, environment configuration, machine credentials, orchestration helpers, encrypted transports or Git administrative state. Typesetting indices, caches and duplicate temporary outputs can be regenerated. No essential research artifact required splitting or external large-file storage.

The workspace record is intentionally fixed. Later analyses and review fixes are recorded as subsequent Git commits with their own status and evidence. Use [the repository manifest](../MANIFEST.md) for the current tree.
