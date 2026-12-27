# Fresh specialist review 3 of research commit 4453d31

The review is in referee3-4453d31.md and referee3-4453d31.pdf. The 45-page review refers to the 47-page archived manuscript. A separate independent review of any other version would require updating the mapping and checking the modified arguments afresh.

- archive.sha256 identifies all 13 original TeX files and bridge.pdf.
- coverage.tsv maps the 3,302 nonblank source lines to the per-section review files 01 through 10 and their line numbers. Blank lines are omitted. The text and the mapping are independent of git after freezing.
- urls.tsv records source PDF URLs and hashes. The source PDFs are excluded from the portable package. The paper by Penrose (1965) is recorded in the manuscript bibliography, and its missing full text is explicitly noted. Pen4 and KSV are the two independent modern theorem references.
- check_nonlinear.py, check_ricci.py and check_moments.py use Python and SymPy. Run each with python3 from this directory. The expected outputs are nonlinear.log, ricci.log and moments.log.
- coverage.py requires a neighboring frozen4453d31/manuscripts directory containing the archived files. It also enumerates matching .url and .pdf pairs in a local sources directory. The latter is omitted from the portable bundle. Run coverage.py only on an audit workspace containing both sets of files, since it regenerates the ledgers.
- assemble.py produces the combined Markdown and the intermediary for the PDF without reading the archive. The full format.sh is for the original review workspace, with Pandoc, XeLaTeX and Noto text fonts installed. To typeset from the portable files alone, omit its coverage.py command to retain the ledgers.

