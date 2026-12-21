#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${PYTHON:=python3}"
if [ -n "${PYTHONOPTIMIZE:-}" ]; then
    echo "Enable Python assertions to run these checks." >&2
    exit 1
fi
export OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
case "${1:-exact}" in
    exact)
        "$PYTHON" --version
        for program in three cert boxes rule; do
            "$PYTHON" -B -u "$program.py"
        done ;;
    tickets)
        "$PYTHON" -B -u tickets.py ;;
    replay)
        "$PYTHON" -B -u audit.py ;;
    supporting)
        for program in ratios all_powers norm_tables norm_general; do
            echo "Checking $program"
            "$PYTHON" -B -u checks/"$program".py
        done
        echo "Checking ratio_voting"
        "$PYTHON" -B -u examples/ratio_voting.py ;;
    *)
        echo 'Choose exact, tickets, replay or supporting.' >&2
        exit 2 ;;
esac
