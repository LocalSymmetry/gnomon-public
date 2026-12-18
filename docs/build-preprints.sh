#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
command -v latexmk >/dev/null || { echo "Install latexmk and a LaTeX distribution." >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
build() {
  local dir=$1 name=$2
  mkdir -p "$work/$name"
  (
    cd "$root/$dir"
    latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
      -outdir="$work/$name" main.tex
  )
  local log="$work/$name/main.log"
  if grep -Eq 'There were undefined (references|citations)|LaTeX Warning: (Reference|Citation) .* undefined' "$log"; then
    echo "Unresolved references in $dir/main.tex" >&2
    exit 1
  fi
}
kv=preprints/gauge-calibrated-kv-compaction
eeg=preprints/neural-signal-discovery-and-info-theory/paper1
build "$kv" gauge-calibrated-kv-compaction
build "$eeg" target-priced-neural-signal-acquisition
cp -- "$work/gauge-calibrated-kv-compaction/main.pdf" "$root/$kv/gauge-calibrated-kv-compaction.pdf"
cp -- "$work/target-priced-neural-signal-acquisition/main.pdf" "$root/$eeg/target-priced-neural-signal-acquisition.pdf"
