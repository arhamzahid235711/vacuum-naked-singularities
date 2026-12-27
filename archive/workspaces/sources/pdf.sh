set -e
for id in "$@"; do
 base=${id##*/}
 if [ ! -s "$base.txt" ]; then curl -fsSL --retry 2 "https://arxiv.org/pdf/$id" -o "$base.pdf" && pdftotext -layout "$base.pdf" "$base.txt"; fi
done
