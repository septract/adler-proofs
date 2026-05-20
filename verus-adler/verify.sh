#!/usr/bin/env bash
# Verify the verus-adler crate. Pass extra args through to verus (e.g. --rlimit=60).
set -e
cd "$(dirname "$0")"
exec verus src/lib.rs "$@"
