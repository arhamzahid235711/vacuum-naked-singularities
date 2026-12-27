set -e
cd "$(dirname "$0")"
for f in ../*.md; do
 n=$(basename "$f" .md)
 pandoc -f markdown+tex_math_dollars+tex_math_single_backslash -V 'geometry:margin=2cm' -V documentclass=article --standalone -t latex --output="$n.tex" "$f"
 pdflatex -interaction=nonstopmode "$n.tex" > "$n.console"
 echo ==== "$n"
 grep -E '^! |full \\hbox|Warning' "$n.console" | head -45 || true
done
