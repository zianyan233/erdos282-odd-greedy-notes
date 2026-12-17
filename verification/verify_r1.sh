#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE

run() {
    printf '\n+'
    printf ' %q' "$@"
    printf '\n'
    "$@"
    printf 'exit status 0\n'
}

printf 'Odd greedy, Session 1. Reproduce from the workspace root with bash verify.sh\n'
printf 'Finite enumerations use assertions. Analytic asymptotics and the full growth theorems are paper proofs.\n'
run python3 --version
run python3 experiments/root_growth.py
run python3 experiments/symbol_graph.py 16 25 30 31
run python3 experiments/theory_graph.py 16 31
run python3 experiments/cylinders.py
run python3 experiments/orbits.py
run python3 experiments/departures.py
run python3 experiments/diagonal.py 18
run bash proofs/check.sh
run sha256sum experiments/*.py proofs/*.lean proofs/check.sh verify.sh
printf '\nAll checks passed. No proof of the unrestricted upstream target is claimed.\n'
