#!/usr/bin/env bash
set -euo pipefail
archive="$RUNNER_TEMP/lean-4.36.0-linux.tar.zst"
digest=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
if ! echo "$digest  $archive" | sha256sum --check --status; then
  curl -fsSL --retry 3 --max-time 160 -o "$archive" https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
fi
echo "$digest  $archive" | sha256sum --check
mkdir -p "$RUNNER_TEMP/lean-ci"
tar --zstd -xf "$archive" --strip-components=1 -C "$RUNNER_TEMP/lean-ci"
if [[ "${SNR_REFERENCE_ONLY:-0}" != 1 ]]; then
  docker pull "$(cat formal/image.txt)"
fi
echo "SNR_LEAN_HOME=$RUNNER_TEMP/lean-ci" >> "$GITHUB_ENV"
