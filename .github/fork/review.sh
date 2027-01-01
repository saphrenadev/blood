#!/usr/bin/env bash
# Flag landed commits and equivalent diffs, never drop a fork change automatically.
set -euo pipefail
tip=${1:?upstream revision}
git cherry "$tip" HEAD > "$RUNNER_TEMP/cherry"
while read -r issue commit; do
  sha=$(git rev-parse "$commit^{commit}")
  if git merge-base --is-ancestor "$sha" "$tip" || grep -Fxq -- "- $sha" "$RUNNER_TEMP/cherry"; then
    echo "- Review #$issue. Upstream contains $sha or an equivalent patch."
  fi
done <<'PATCHES'
1 1235e2963
2 1e6283583
3 f917c076c
4 4e235781d
5 6194a4699
7 633c859c1
7 e5d2bace3
7 e7f0b8f91
9 d1a4ead0d
10 2e7c674b9
11 de0190495
12 e0e7a4bbe
PATCHES
