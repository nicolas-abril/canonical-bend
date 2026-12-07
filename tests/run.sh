#!/bin/bash
# Runs canonical-bend on every test case and compares each hole's status with
# the expected one. Needs BEND3 (a stock bend3 binary with base.bend beside
# it). Wrap it in your own time/memory limits on a shared machine; each case
# is also bounded by --timeout and --max-mem below.
#   usage: BEND3=/path/to/bend3 tests/run.sh [case-name...]
set -u
cd "$(dirname "$0")/.."
BIN=${CANONICAL_BEND:-target/release/canonical-bend}
: "${BEND3:?set BEND3 to a bend3 binary}"
[ -x "$BIN" ] || { echo "build first: cargo build --release"; exit 2; }

# case : expected statuses of its holes, in report order
EXPECT=(
  "nat_add_zero:filled"
  "nat_add_succ:filled"
  "list_append_nil:filled"
  "list_length_append:filled"
  "inside_body:filled,filled"
  "program_spec:filled"
  "uses_dep:filled,filled"
  "false_goal:not found"
  "unsupported:unsupported"
)

pass=0; fail=0
for e in "${EXPECT[@]}"; do
  name=${e%%:*}; want=${e#*:}
  if [ $# -gt 0 ] && [[ ! " $* " == *" $name "* ]]; then continue; fi
  start=$(date +%s)
  out=$("$BIN" "tests/cases/$name.bend" --json --timeout 30 --max-mem 1024 2>/dev/null)
  secs=$(( $(date +%s) - start ))
  got=$(printf '%s' "$out" | grep -o '"status": "[^"]*"' | sed 's/"status": "//; s/"$//' | paste -sd, -)
  if [ "$got" = "$want" ]; then
    pass=$((pass + 1)); echo "ok   $name ($got, ${secs}s)"
  else
    fail=$((fail + 1)); echo "FAIL $name: want [$want], got [$got] (${secs}s)"
    printf '%s\n' "$out" | head -c 2000; echo
  fi
done
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
