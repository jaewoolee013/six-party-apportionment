#!/usr/bin/env bash
# Standalone clean build, no trusted project oleans.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo 'Expected Lean 4.19.0'; exit 1; }
case "${1:---fetch}" in
  --fetch)
    # Interpret the pinned cache client so the build needs no native cache executable.
    lake build Cache.Main
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import Mathlib/{print $2}' F07/Spec.lean)
    root="$PWD/.lake/packages/mathlib"
    deps="$PWD/.lake/packages"
    ;;
  --local)
    root="${F07_MATHLIB:?Set F07_MATHLIB to the absolute mathlib4 directory}"
    deps="${F07_DEPS:-$root/.lake/packages}"
    ;;
  *) echo 'usage: bash verify.sh [--local|--fetch]'; exit 2 ;;
esac
[[ -f "$root/.lake/build/lib/lean/Mathlib/Data/Real/Archimedean.olean" ]] || exit 1
work=$(mktemp -d "$PWD/recheck.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/lib/F07" "$work/neg/F07" "$work/src/F07"
export LEAN_PATH="$work/lib:$root/.lake/build/lib/lean"
for dir in "$deps"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then export LEAN_PATH="$LEAN_PATH:$dir"; fi
done
for mod in Spec Table; do
  sed 's/^noncomputable def /def /' "F07/$mod.lean" > "$work/src/F07/$mod.lean"
done
if command -v sha256sum >/dev/null; then
  (cd "$work" && sha256sum -c "$OLDPWD/verify/frozen.sha256")
else
  (cd "$work" && shasum -a 256 -c "$OLDPWD/verify/frozen.sha256")
fi
echo FROZEN_STATEMENTS_OK
opts=(-j2 -DwarningAsError=true)
while read -r m; do
  echo "BUILD $m"
  lean "${opts[@]}" -o "$work/lib/$m.olean" "$m.lean"
done < modules
lean "${opts[@]}" Audit.lean
lean "${opts[@]}" verify/Controls.lean
lean "${opts[@]}" --run verify/Replay.lean
# A real added axiom, not merely a string, must be detected.
printf 'import F07\naxiom F07.forbiddenProbe : False\n' > "$work/neg/F07/Bad.lean"
(cd "$work/neg" && lean "${opts[@]}" -o F07/Bad.olean F07/Bad.lean)
cp "$work/neg/F07/Bad.olean" "$work/lib/F07/Bad.olean"
if lean "${opts[@]}" --run verify/Replay.lean negative >"$work/reject" 2>&1; then
  echo 'Bad module passed'; exit 1
fi
grep -F "FORBIDDEN_AXIOM F07.forbiddenProbe" "$work/reject" >/dev/null || { cat "$work/reject"; exit 1; }
echo "BAD_AXIOM_REJECTED F07.forbiddenProbe"
# Require an actual failure on a false threshold example.
sed 's/¬ y 3 + y 4 ≤ 378/y 3 + y 4 ≤ 378/' verify/Controls.lean > "$work/Threshold.lean"
if lean "${opts[@]}" "$work/Threshold.lean" > "$work/cut" 2>&1; then
  echo 'Stale threshold passed'; exit 1
fi
grep -F "error: tactic 'decide' proved that the proposition" "$work/cut" > /dev/null
grep -F "is false" "$work/cut" > /dev/null
echo WRONG_THRESHOLD_REJECTED
echo FC07_ALL_CHECKS_PASSED
