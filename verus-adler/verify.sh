#!/usr/bin/env bash
# Verify the verus-adler crate. Pass extra args through to verus, e.g.
#   ./verify.sh --no-cheating       # additionally ban assume/admit/external_body
#   ./verify.sh --rlimit=1200       # bump global resource limit
set -e
cd "$(dirname "$0")"
exec verus src/lib.rs --crate-type=lib "$@"
