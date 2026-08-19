#!/bin/sh
set -eu

mechanization_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$mechanization_dir"

lake build CausalCapabilities.DoSemantics
lake env lean DoSemanticsAudit.lean

if grep -nE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)|(^|[[:space:]])axiom[[:space:]]' \
    CausalCapabilities/DoSemantics.lean CausalCapabilities/DoSemantics/*.lean; then
  echo "placeholder proof or custom axiom found" >&2
  exit 1
fi

echo "Do-semantics Lean build and trust audit passed."
