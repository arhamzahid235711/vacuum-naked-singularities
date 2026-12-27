#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 coverage.py > coverage.log
python3 assemble.py
cd format
cat > header.tex <<'EOF'
\usepackage{fancyhdr}
\usepackage{xcolor}
\definecolor{navy}{HTML}{193451}
\definecolor{muted}{HTML}{406080}
\pagestyle{fancy}
\fancyhf{}
\lhead{\footnotesize\color{muted}\sffamily INDEPENDENT SPECIALIST REVIEW 3}
\rhead{\footnotesize\color{muted}\sffamily MANUSCRIPT 4453d31}
\cfoot{\footnotesize\thepage}
\setlength{\headheight}{16pt}
\setlength{\parskip}{6pt plus 1pt}
\setlength{\emergencystretch}{4em}
\usepackage{titlesec}
\titleformat{\section}{\LARGE\sffamily\bfseries\color{navy}}{\thesection}{0.8em}{}
\titleformat{\subsection}{\Large\sffamily\bfseries\color{navy}}{\thesubsection}{0.8em}{}
EOF
pandoc -f markdown+tex_math_single_backslash+tex_math_dollars -t latex -s --toc --toc-depth=2 --include-in-header=header.tex -V title='Independent specialist review 3' -V subtitle='Weak characteristic instability and complete null infinity' -V author='Frozen research draft 4453d31' -V geometry:margin=0.95in -V fontsize=10pt -V documentclass=article -V papersize=a4 -V mainfont="Noto Serif" -V sansfont="Noto Sans" -V mathfont="Latin Modern Math" -V colorlinks=true -V linkcolor=navy -o review.tex review.md
for pass in 1 2 3;do
  xelatex -interaction=nonstopmode -halt-on-error review.tex > run$pass.log || { tail -55 run$pass.log; exit 1; }
done
grep -E 'Overfull|Missing character|undefined|Warning:' run3.log | head -45 || true
pdfinfo review.pdf | grep -E 'Pages:|Page size'
cp review.pdf ../referee3-4453d31.pdf

