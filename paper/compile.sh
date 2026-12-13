#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.local/bin:$HOME/.TinyTeX/bin/x86_64-linux:$PATH"
cd "$DIR"

if ! command -v pdflatex >/dev/null 2>&1; then
  echo "ERROR: pdflatex not found in PATH ($PATH)." >&2
  exit 1
fi

echo "Compiling GuilleraSupercong.tex (pass 1/2)..."
pdflatex -interaction=nonstopmode -halt-on-error GuilleraSupercong.tex >/dev/null
echo "Compiling GuilleraSupercong.tex (pass 2/2)..."
pdflatex -interaction=nonstopmode -halt-on-error GuilleraSupercong.tex >/dev/null

echo "Build succeeded: $DIR/GuilleraSupercong.pdf"
if command -v pdfinfo >/dev/null 2>&1; then
  pdfinfo "$DIR/GuilleraSupercong.pdf" | grep -E "^(Pages|Page size|File size):" || true
fi
