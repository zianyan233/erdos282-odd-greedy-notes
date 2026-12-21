#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
mkdir -p .build
g++ -std=c++20 -Wall -Wextra -O3 verification/traps.cpp -o .build/traps
{
  for args in "120 120 8 1" "140 140 4 7" "90 90 6 5" "180 19 8 9" "160 13 8 15" "95 11 12 9"; do
    echo "height prime_cap period cancellation_cap = $args"
    .build/traps $args
  done
} 2>&1 | tee verification/search.log
python3 verification/check_search.py
