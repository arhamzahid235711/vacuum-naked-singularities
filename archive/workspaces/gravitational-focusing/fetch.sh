for x in "$@"; do
  p=${x#*/}; p=${x%%/*}-${x##*/}; if ! echo "$x"|grep -q /; then p=$x; fi
  if [ ! -f "$p.pdf" ]; then curl -fsSL --max-time 90 "https://arxiv.org/pdf/$x" -o "$p.pdf"; fi
  if [ -s "$p.pdf" ]; then pdftotext -layout "$p.pdf" "$p.txt"; echo "$x" "$(wc -c < "$p.txt")"; fi
done
