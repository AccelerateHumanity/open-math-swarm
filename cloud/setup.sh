#!/usr/bin/env bash
# Prepare a fresh Linux machine: Lean, the pinned Formal Conjectures checkout with Mathlib's
# prebuilt files, and this repository's checker. Safe to run again. Takes about 5 to 10 minutes.
set -euo pipefail
FC_SHA=5f2098d5aa4410777edbbc2d49b5b8671eec7835
MIRROR=https://github.com/AccelerateHumanity/open-math-swarm/releases/download/lab
REPO="$(cd "$(dirname "$0")/.." && pwd)"
LAB="${SWARM_LAB:-$HOME/lab}"
mkdir -p "$LAB"
cd "$LAB"
say() { echo "[setup $(date +%H:%M:%S)] $*"; }

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lake >/dev/null; then
  say "installing elan"
  curl -sSfL https://github.com/leanprover/elan/releases/download/v1.4.2/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz
  ./elan-init -y --default-toolchain none >/dev/null
fi
if [ ! -d fc/.git ]; then
  git init -q fc
  git -C fc remote add origin https://github.com/google-deepmind/formal-conjectures
fi
if [ "$(git -C fc rev-parse HEAD 2>/dev/null || true)" != "$FC_SHA" ]; then
  say "fetching Formal Conjectures at $FC_SHA"
  git -C fc fetch -q --depth 1 origin "$FC_SHA"
  git -C fc checkout -q -f FETCH_HEAD
fi
python3 "$REPO/checker/setup_fc.py" fc "$REPO"
cd fc
if ! lean --version >/dev/null 2>&1; then
  # elan could not download the toolchain from its usual host: take it from GitHub instead.
  V="$(sed 's/.*://' lean-toolchain)"
  say "fetching Lean $V from GitHub"
  command -v zstd >/dev/null || (apt-get update -qq && apt-get install -y -qq zstd) || true
  curl -sSfL "https://github.com/leanprover/lean4/releases/download/$V/lean-${V#v}-linux.tar.zst" | tar --zstd -x -C "$LAB"
  elan toolchain link "$(cat lean-toolchain)" "$LAB/lean-${V#v}-linux"
fi
say "Lean: $(lean --version)"
command -v pdftotext >/dev/null || (apt-get update -qq && apt-get install -y -qq poppler-utils) >/dev/null 2>&1 || true
say "downloading Mathlib's prebuilt files"
# The cache tool keeps trying thousands of files when its host is blocked, so ask the host first.
if curl -sS -o /dev/null -m 15 https://cache.mathlib.org/ 2>/dev/null; then
  lake exe cache get
elif curl -sSfL -o SHA256SUMS "$MIRROR/SHA256SUMS"; then
  say "cache.mathlib.org is blocked: taking the copy published as a release of this repository"
  awk '{print $2}' SHA256SUMS | while read -r f; do curl -sSfL --retry 3 -o "$f" "$MIRROR/$f"; done
  sha256sum -c SHA256SUMS
  command -v zstd >/dev/null || (apt-get update -qq && apt-get install -y -qq zstd) || true
  mkdir -p "$HOME/.cache" .lake
  cat mathlib-cache.tar.part* | tar -C "$HOME/.cache" -xf -
  tar -C .lake --zstd -xf fc-build.tar.zst
  rm -f mathlib-cache.tar.part* fc-build.tar.zst SHA256SUMS
  lake exe cache unpack
else
  say "no prebuilt files within reach: compiling Mathlib from source instead (an hour or more)"
fi
say "building the shared helper library"
lake build FormalConjecturesUtil
say "ready: $LAB/fc ($(nproc) CPUs, $(free -g | awk '/Mem/{print $2}') GB RAM, $(df -h --output=avail "$LAB" | tail -1 | tr -d ' ') disk free)"
