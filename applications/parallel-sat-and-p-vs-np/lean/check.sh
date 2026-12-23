#!/bin/sh
# Typecheck Lean files against Mathlib without taking the lake build lock.
# Usage: ./check.sh SatEnumeration/Foo.lean
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
cd "$(dirname "$0")" && exec lake env lean "$@"
