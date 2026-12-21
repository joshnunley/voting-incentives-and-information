#!/bin/sh
# Use a Mathlib checkout with compiled dependencies. Do not write into it.
set -eu
cd "$(dirname "$0")"
deps=${MATHLIB_PACKAGES:-.lake/packages}
if ! test -d "$deps/mathlib/.lake/build/lib/lean/Mathlib"; then
    printf '%s\n' 'Run lake update and lake exe cache get here, or set MATHLIB_PACKAGES to a .lake/packages directory with a built Mathlib v4.33.1.' >&2
    exit 1
fi
if test -n "${LEAN_BUILD_DIR:-}"; then
    out=$LEAN_BUILD_DIR
    mkdir -p "$out"
else
    out=$(mktemp -d "${TMPDIR:-/tmp}/lean-preprint.XXXXXXXX")
    trap 'rm -rf "$out"' EXIT
fi
LEAN_PATH="$out"
for dir in "$deps"/*/.lake/build/lib/lean; do
    test -d "$dir" && LEAN_PATH="$LEAN_PATH:$dir"
done
export LEAN_PATH
if test "$#" -eq 0; then set -- $(cat modules.txt); fi
for file in "$@"; do
    printf '\nChecking %s\n' "$file"
    lean +"$(cat lean-toolchain)" -DwarningAsError=true -o "$out/${file%.lean}.olean" "$file"
done
