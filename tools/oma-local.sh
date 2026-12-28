#!/usr/bin/env bash
# Run from Git Bash on Windows. Keep all downloaded dependencies in the workspace.
set -eu
cd "$(dirname "$0")/.."
project="$PWD"
export ELAN_HOME="$(cygpath -m "$project/.local/elan")"
export MATHLIB_CACHE_DIR="$(cygpath -m "$project/.local/mathlib-cache")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONUTF8=1
export PYTHONIOENCODING=utf-8
export PATH="$HOME/.elan/bin:/c/Program Files/GitHub CLI:$PATH"
# Git Bash has no python3 shim. Python snippets in oma.sh embed MSYS paths.
# Convert the project prefix in inline Python only. MSYS handles normal path arguments.
export OMA_PROJECT_POSIX="$project"
export OMA_PROJECT_WIN="$(cygpath -m "$project")"
python3() {
  local -a args=("$@")
  local i
  for ((i=1; i<${#args[@]}; i++)); do
    if [[ ${args[i-1]} == -c ]]; then
      args[i]="${args[i]//"$OMA_PROJECT_POSIX"/"$OMA_PROJECT_WIN"}"
      break
    fi
  done
  command python -X utf8 "${args[@]}"
}
export -f python3
if [[ ${1:-} == current ]]; then
  shift
  export OMA_FC="$project/.oma-upstream/.oma/formal-conjectures"
  cd .local/current
  [[ $(git rev-parse HEAD) == 41d1bcab644d6c4e55896fe5f5b63046b409dfcb ]] || exit 2
  export OMA_LINT_BASE="$(git rev-parse HEAD)"
  git diff --quiet HEAD -- tools data reductions proofs || exit 2
  [[ "$(git -C "$OMA_FC" rev-parse HEAD)" == "$(python3 -I -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')" ]] || exit 2
else
  cd .oma-upstream
fi
case "${1:-}" in
  cache) cd .oma/formal-conjectures; lake exe cache get ;;
  prepare)
    # Use the original three imports by default, or name the reduction modules.
    # This never issues a proof verdict. The official check repeats these steps.
    upstream="$PWD"
    cd "${OMA_FC:-.oma/formal-conjectures}"
    modules=(OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
             OMAReductions.R_ComplexityTheory_P_ne_NP_R12
             OMAReductions.R_ComplexityTheory_P_ne_NP_R18)
    shift
    if (( $# )); then
      modules=()
      for route in "$@"; do
        if [[ ! $route =~ ^R[0-9]+(\.H[0-9]+\.R[0-9]+)*$ ]]; then
          echo "Expected a relative reduction name, got $route" >&2
          exit 2
        fi
        modules+=("OMAReductions.R_ComplexityTheory_P_ne_NP_${route//./_}")
      done
    fi
    for item in "${modules[@]}"; do
      lean --run "$upstream/tools/oma_stage.lean" "$upstream" "$item"
      (cd "$upstream" && python3 -I tools/lint.py --merged "${OMA_FC:-$upstream/.oma/formal-conjectures}" "$item")
    done
    lake build "${modules[@]}"
    ;;
  lint) python3 -I tools/lint.py "proofs/$2.lean" data/catalog.json ;;
  check|brief) bash tools/oma.sh "$@" ;;
  *) echo "Usage: bash tools/oma-local.sh cache | prepare [REDUCTION ...] | (brief|lint|check) ID" >&2; exit 2 ;;
esac
