#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the working concordance to compiled TeX labels and public Lean names.

Presence, locations and statement fingerprints are mechanical tests. None of
these checks decides whether two statements have the same mathematical meaning.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
AUX = ROOT / "build/paper/main.aux"
DOCS = ROOT / "docs"
INDEX = DOCS / "manuscript-index.md"
RECORDS = DOCS / "claims.json"
ENVIRONMENTS = "definition|theorem|proposed|lemma|proposition|assumption|corollary|remark"
ITEM = re.compile(
    r"\\begin\{(" + ENVIRONMENTS + r")\}\[([^\]\n]+)\]\\label\{([^}]+)\}.*?\\end\{\1\}", re.S
)
INPUT = re.compile(r"\\input\{(sections/[a-z]+)\}")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"Duplicate key {key}")
        obj[key] = value
    return obj


def statements(source, visited):
    require(source not in visited, f"Repeated input {source}")
    visited.add(source)
    text = source.read_text()
    count = len(re.findall(r"\\begin\{(" + ENVIRONMENTS + r")\}", text))
    matches = list(ITEM.finditer(text))
    require(count == len(matches), f"Add a title and a label to each statement in {source}")
    for match in sorted([*matches, *INPUT.finditer(text)], key=lambda m: m.start()):
        if match.re == INPUT:
            yield from statements(PAPER / (match[1] + ".tex"), visited)
        else:
            start = 1 + text.count("\n", 0, match.start())
            end = start + match[0].count("\n")
            yield match, source.relative_to(ROOT), start, end


def targets(rows):
    return {(name, module) for row in rows.values()
            for name, module in row["components"].items()}


def verify_names(rows, audit):
    found = set()
    for line in audit.read_text().splitlines():
        fields = line.split("\t")
        if fields[0] in {"theorem", "declaration"}:
            require(len(fields) == 4, f"Malformed entry {line}")
            found.add((fields[1], fields[3]))
    cited = targets(rows)
    require(cited and cited <= found, f"Missing or relocated names {sorted(cited - found)}")
    print(f"Found {len(cited)} distinct cited components in the public axiom report.")


def tex_labels():
    require(AUX.is_file(), "Build the paper with verification/build-paper.py first.")
    return unique((name, (n, page)) for name, n, page in re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{([0-9]+)\}.*\{theorem\.[^}]+\}",
        AUX.read_text(), re.M))


def source_link(decl, module):
    relative = Path("formalization", *module.split(".")).with_suffix(".lean")
    require((ROOT / relative).is_file(), f"Missing Lean file {relative}")
    return f"[\x60{decl}\x60](../{relative})"


def render(rows):
    labels = tex_labels()
    entries = list(statements(PAPER / "main.tex", set()))
    keys = [m[3] for m, *_ in entries]
    require(len(set(keys)) == len(keys) > 0, "Missing or repeated statement labels")
    for target, names in [("claim inventory", set(rows)), ("compiled labels", set(labels))]:
        mismatch = names ^ set(keys)
        require(not mismatch, f"Statement mismatch with {target}: {sorted(mismatch)}")
    numbered = Counter(m[1] for m, *_ in entries)
    status = {
        "open": "Outstanding proof obligation",
        "partial": "Partially formalized argument",
        "implication": "Formalized implication with outstanding hypotheses",
        "context": "Definition, assumption or explanatory remark",
        "complete": "Complete Lean proof with reviewed correspondence",
    }
    result = [
        "# Numbered statements and formal coverage", "",
        "This index links the full statements in the [manuscript](../paper/main.pdf) "
        "to checked components or open obligations. See the [mathematical concordance]"
        "(formalization-map.md) for definitions, hypotheses and derivations.", "",

        "The [principal proposition](principal.md) specifies the intended conclusion. "
        "It has no end-to-end Lean proof. Each entry distinguishes a proof obligation, "
        "partial argument, proved implication with missing geometric hypotheses, "
        "or context requiring no separate proof. Complete status requires a proof "
        "and an independent correspondence review. No entry has that status.", "",
        "The index includes definitions, assumptions and remarks. Unnumbered arguments "
        "and external results need additional checks. The [records](claims.json) "
        "bind each entry to the TeX statement with whitespace normalized. A "
        "fingerprint does not cover ambient conventions, referenced hypotheses "
        "or a subsequent proof. Regenerate with the [correspondence script]"
        "(../verification/correspondence.py).", "",
    ]
    part = ""
    for m, file, first, last in entries:
        env, title, key = m.groups()
        row = rows[key]
        digest = hashlib.sha256(" ".join(m[0].split()).encode()).hexdigest()
        require(digest == row["statement_sha256"], f"Statement changed. Review {key} ({digest})")
        require(row["remaining"].strip(), f"No scope for {key}")
        require(row["status"] in status, f"Unknown status for {key}")
        if row["status"] in {"partial", "implication", "complete"}:
            require(bool(row["components"]), f"No formalization linked to {key}")
        if row["status"] == "complete":
            require(row.get("review") and (DOCS / row["review"]).is_file(), f"No review for {key}")
        n, page = labels[key]
        if n.split(".")[0] != part:
            part = n.split(".")[0]
            result += [f"## Section {part}", ""]
        kind = "Proposed theorem" if env == "proposed" else env.capitalize()
        result += [f"### [{kind} {n}](../{file}#L{first}-L{last}) · {title}", "",
                   f"**{status[row['status']]}** · [Page {page}](../paper/main.pdf#page={page})", ""]
        components = [source_link(name, mod) for name, mod in row["components"].items()]
        result += [", ".join(components) if components else "No mapped declaration.", "",
                   row["remaining"], ""]
    print(f"Indexed {len(entries)} numbered items from the compiled paper. {dict(numbered)}")
    return "\n".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--audit", type=Path, help="compare names with Audit.lean output only")
    modes.add_argument("--write", action="store_true", help="update docs/manuscript-index.md")
    opts = parser.parse_args()
    rows = json.loads(RECORDS.read_text(), object_pairs_hook=unique)
    if opts.audit:
        verify_names(rows, opts.audit)
        return
    doc = render(rows)
    if opts.write:
        INDEX.write_text(doc)
    else:
        require(doc == INDEX.read_text(), "Regenerate the manuscript index after checking changes.")


if __name__ == "__main__":
    main()
