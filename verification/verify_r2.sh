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
printf 'Odd greedy, Session 2. Reproduce with bash verify_r2.sh\n'
printf 'Paper proofs, external preprint statements and asymptotics are outside these checks.\n'
run python3 --version
run python3 experiments/r2_critic_graph.py
run python3 experiments/r2_adelic_galois.py
run python3 experiments/r2_adelic_trees.py --deep
run python3 experiments/r2_height.py
run python3 experiments/r2_jump_graph.py
run python3 experiments/r2_growth_checks.py
run bash proofs/check_r2.sh
run python3 experiments/r2_adelic_split.py
run sha256sum experiments/r2*.py experiments/{symbol_graph,cylinders,diagonal,root_growth}.py proofs/r2*.lean proofs/check_r2.sh verify_r2.sh atg-ref/*.pdf
printf '\nRound 2 checks passed. No verification of the unrestricted conjecture is claimed.\n'
