#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
out="$(mktemp -d "$root/verification/.tex.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
for pass in 1 2; do
  echo "PDF pass $pass"
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" paper/main.tex >"$out/compile" ||
    { cat "$out/compile"; exit 1; }
done
if grep -Ei 'warning|overfull|underfull|^!' "$out/compile"; then
  exit 1
fi
grep -F 'Output written on' "$out/compile" -A2
cp "$out/main.pdf" paper/main.pdf
sha256sum paper/main.tex paper/main.pdf
