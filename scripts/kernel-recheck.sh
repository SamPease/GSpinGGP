#!/usr/bin/env bash
# Independent re-check of the main theorem by Lean's kernel.
#
# `lake comparator` (part of the Lean toolchain) builds GSpinGGP/Challenge.lean, which restates
# `local_ggp` without proof, and GSpinGGP/Main.lean, writes both out with everything they depend on
# (Mathlib included), and works from those exports in fresh processes. It fails unless
#   * `local_ggp` in Main.lean has exactly the statement in Challenge.lean;
#   * every axiom its proof depends on is permitted: Lean's three standard axioms, those listed in
#     scripts/main-axioms.txt, and `sorryAx` (until the last `sorry` on the path is gone);
#   * the kernel accepts every declaration the proof depends on.
# It does not check that the definitions in the statement, or the cited axioms, say what they should.
#
# Needs Linux with `bwrap` (bubblewrap) and unprivileged user namespaces. Extra arguments go to
# `lake comparator`, for instance `--inadvisably-no-sandbox` for a trial on another system.
#
# Usage: scripts/kernel-recheck.sh [lake comparator options]
set -euo pipefail
cd "$(dirname "$0")/.."
LAKE="${LAKE:-lake}"

config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - > "$config" <<'PY'
import json
listed = open("scripts/main-axioms.txt", encoding="utf-8").read().split()
print(json.dumps({
    "challenge_module": "GSpinGGP.Challenge",
    "solution_module": "GSpinGGP.Main",
    "theorem_names": ["GSpinGGP.local_ggp"],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound", "sorryAx", *listed],
}, indent=2))
PY
cat "$config"
"$LAKE" comparator --config="$config" "$@"
