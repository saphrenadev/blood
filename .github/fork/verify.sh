#!/usr/bin/env bash
set -euo pipefail
export BLOOD_JOBS=2 BLOOD_DB="$RUNNER_TEMP/db" BLOOD_CACHE_DIR="$RUNNER_TEMP/cache"
# Download the latest release and check the digest from GitHub's release metadata.
curl -fsSL --retry 3 https://api.github.com/repos/anomalyco/blood/releases/latest > "$RUNNER_TEMP/release.json"
read -r url digest < <(jq -er '.assets[] | select(.name | endswith("-linux-x86_64.tar.gz")) | [.browser_download_url,.digest] | @tsv' "$RUNNER_TEMP/release.json")
[[ $url == https://github.com/anomalyco/blood/releases/download/* && $digest =~ ^sha256:[0-9a-f]{64}$ ]]
curl -fsSL --retry 3 "$url" -o "$RUNNER_TEMP/seed.tgz"
echo "${digest#sha256:}  $RUNNER_TEMP/seed.tgz" | sha256sum -c -
mkdir "$RUNNER_TEMP/seed"
tar xzf "$RUNNER_TEMP/seed.tgz" -C "$RUNNER_TEMP/seed"
bin="$RUNNER_TEMP/seed"
[[ -x $bin/blood && -d $bin/std-store ]]
export PATH="$bin:$PATH" BLOOD_STD_STORE=0
blood --version
blood --all-errors check compiler/ pkg/bsqlite/ pkg/crypto/
blood build --dev blood.drive.main -o "$RUNNER_TEMP/blood-new"
blood build --dev bdev.main -o "$RUNNER_TEMP/bdev"
# These paths deliberately fail closed if upstream moves a regression suite.
files=(
  compiler/{codegen/bir_tests,bir/bir_ops_tests,link/own_sink_tests,query/close/snapshot_wire_tests,llvm/llvm_scrub_tests}.blood
  compiler/drive/{cli/rewrite/fold_tests,cli_parse_tests,format_tests,hash_wipe_tests,scrub_e2e_tests,test_run/{plan_tests,verdicts_tests},lsp/lsp_tests}.blood
  compiler/{lsp/{format_tests,lsp_tests},print/{format_tests,format/{model_tests,property_tests,smoke_tests,work_tests}}}.blood
  pkg/bsqlite/{schema/alter_tests,session/pragma_tests,tree/secure_delete_tests,functions/random_tests,trigger_tests}.blood
  pkg/crypto/{crypto_tests,awslc/awslc_tests}.blood std/hash_tests.blood
)
for file in "${files[@]}"; do test -s "$file"; done
blood --all-errors test --timeout 240 "${files[@]}"
# Migration notes apply to newly imported commits, not historic fork patches.
BASE_REF="$GITHUB_SHA" "$RUNNER_TEMP/bdev" kaizen --strict
BLOOD_STD_STORE="$bin/std-store" "$RUNNER_TEMP/bdev" ci ratchet-diff --base "$TIP" --ratchet lint --scope std --scope compiler --include-advice
"$RUNNER_TEMP/blood-new" fmt --print-config
"$RUNNER_TEMP/blood-new" --db "$RUNNER_TEMP/new-db" test --release --engine native std/hash_tests.blood -k blake3
