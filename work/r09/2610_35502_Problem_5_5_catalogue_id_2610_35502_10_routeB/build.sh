#!/bin/bash
# usage: build.sh parts... ; concatenates parts and probes
cd "$(dirname "$0")"
{ sed '/^end Swarm$/d' p1.lean; for f in "$@"; do cat $f; echo; done; echo "end Swarm"; } > all.lean
cd /home/user/open-math-swarm; python3 cloud/leancheck.py --probe $OLDPWD/all.lean 2>&1 | head -${LINES_MAX:-90}
