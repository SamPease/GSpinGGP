#!/usr/bin/env bash
# Download prebuilt Mathlib and Tau Ceti build outputs, so that `lake build` only compiles this
# project. Run from the project root after `lake update` / checkout.
set -euo pipefail
cd "$(dirname "$0")/.."

lake exe cache get

# Tau Ceti's lakefile declares its trusted Lake cache service (see Tau Ceti's README).
lake cache get --package=TauCeti
