#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Mutation checks for the paper and declaration inventories."""
from pathlib import Path
import json
import tempfile
import unittest

import correspondence as c


class Concordance(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads(c.RECORDS.read_text(), object_pairs_hook=c.unique)
        self.key = next(iter(self.rows))

    def test_missing_item(self):
        del self.rows[self.key]
        with self.assertRaisesRegex(SystemExit, "Statement mismatch with claim inventory"):
            c.render(self.rows)

    def test_stale_statement(self):
        self.rows[self.key]["statement_sha256"] = "0" * 64
        with self.assertRaisesRegex(SystemExit, "Statement changed"):
            c.render(self.rows)

    def test_duplicate_key(self):
        with self.assertRaisesRegex(SystemExit, "Duplicate key"):
            json.loads('{"a":1,"a":2}', object_pairs_hook=c.unique)

    def test_missing_or_moved_declaration(self):
        expected = sorted(c.targets(self.rows))
        self.assertTrue(expected)
        name, module = expected[0]
        with tempfile.TemporaryDirectory() as scratch:
            audit = Path(scratch) / "names.txt"
            base = "".join(f"theorem\t{n}\t[]\t{m}\n" for n, m in expected[1:])
            for extra in ("", f"theorem\t{name}\t[]\t{module}.Wrong\n"):
                audit.write_text(base + extra)
                with self.assertRaisesRegex(SystemExit, "Missing or relocated names"):
                    c.verify_names(self.rows, audit)

    def test_incomplete_statement_block(self):
        with tempfile.TemporaryDirectory() as scratch:
            tex = Path(scratch) / "input.tex"
            tex.write_text(r"\begin{lemma}Example\end{lemma}")
            with self.assertRaisesRegex(SystemExit, "Add a title and a label"):
                list(c.statements(tex, set()))


if __name__ == "__main__":
    unittest.main()
