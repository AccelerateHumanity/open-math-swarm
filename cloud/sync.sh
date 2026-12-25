#!/usr/bin/env bash
# Save a slice's working notes to its own branch every few minutes. Usage: cloud/sync.sh NAME [once]
set -u
cd "$(dirname "$0")/.."
NAME="$1"
mkdir -p "work/$NAME"
[ -f "work/$NAME/README.md" ] || cat > "work/$NAME/README.md" <<'TXT'
# Unreviewed working notes

Written by AI agents while working on open problems. **Nothing here is a claim.** Checked and
reviewed results are only in `results/` on the main branch.
TXT
push() {
  # Programs, caches and large data stay on this machine.
  find "work/$NAME" -type f \( -size +1M -o -name '*.pyc' -o -perm -u+x ! -name '*.sh' ! -name '*.py' \) \
    | sed 's|[][*?\\]|\\&|g; s|^|/|' > .git/info/exclude
  git add -A "work/$NAME"
  git diff --cached --quiet || git commit -q -m "Working notes for $NAME (unreviewed)" -m "Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01BkPBJ9s39hwN1apwHaJx63"
  # Some cloud environments only allow branches that start with claude/.
  git push -q origin "HEAD:refs/heads/cloud/$NAME" 2>/dev/null \
    || git push -q origin "HEAD:refs/heads/claude/$NAME" 2>&1 | tail -2
}
if [ "${2:-}" = once ]; then push; exit; fi
while true; do push; sleep 480; done
