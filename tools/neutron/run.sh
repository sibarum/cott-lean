#!/bin/sh
# Runs every session from nothing, and shows each line with its answer. Needs cott-ledger beside cott-lean, built.
cd "$(dirname "$0")" || exit 1
for f in [1-6]-*.txt; do
  echo "######## $f"
  sed 's/^/> /' "$f"; echo "-------- answers, in order"; ../../../cott-ledger/calc < "$f"; echo
done
