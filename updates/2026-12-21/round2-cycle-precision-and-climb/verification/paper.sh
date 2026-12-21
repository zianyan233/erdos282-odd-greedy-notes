#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
mkdir -p .build/tex
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=.build/tex paper/main.tex >.build/tex/pass"$pass".log
done
cp .build/tex/main.pdf paper/main.pdf
grep -E 'Warning|Overfull|Underfull|Output written' .build/tex/main.log | tee verification/paper.log
if grep -Eq 'Overfull|undefined references|Label.*multiply defined' .build/tex/main.log; then
  exit 1
fi
