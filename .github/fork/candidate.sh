#!/usr/bin/env bash
# Run only from the trusted fork checkout. Do not execute upstream merge drivers.
set -euo pipefail
base=$(git rev-parse HEAD)
tip=${1:?upstream commit}
[[ $tip =~ ^[0-9a-f]{40}$ ]]
git fetch --quiet --no-tags https://github.com/anomalyco/blood.git "$tip"
if ! git merge-tree --write-tree "$base" "$tip" > "$RUNNER_TEMP/merge-result"; then
  cat "$RUNNER_TEMP/merge-result"
  exit 1
fi
read -r tree < "$RUNNER_TEMP/merge-result"
# Keep Actions policy and its scripts under owner control. Even a clean upstream
# merge must not change what gets executed by a future privileged workflow.
export GIT_INDEX_FILE="$RUNNER_TEMP/merge-index"
git read-tree "$tree"
git restore --staged --source="$base" -- .github/workflows .github/fork
git write-tree > "$RUNNER_TEMP/tree"
