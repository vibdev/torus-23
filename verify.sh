#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Fetch only the Mathlib dependencies of this project.
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring Mathlib.Topology.Instances.AddCircle.Real

# Use Lean's import parser. Both statements have exactly one explicit dependency.
for file in Torus/Yu.lean Torus/Statements.lean; do
  deps=$(lake env lean --deps "$file")
  while IFS= read -r path; do
    case "$path" in
      */lib/lean/Init.olean|*/lib/lean/Mathlib/Topology/Instances/AddCircle/Real.olean) ;;
      *) echo "Unexpected import in $file: $path" >&2; exit 1 ;;
    esac
  done <<< "$deps"
done
lake build Torus Torus.Answer Torus.Proofs
lake env lean Audit.lean
