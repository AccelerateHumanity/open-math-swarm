#!/bin/bash
# usage: build.sh 1 2 3 : concatenate parts and probe
cd "$(dirname "$0")"
sed '/^end Swarm$/d' parts/p1.lean > all.lean
for i in "${@:2}"; do sed '/^end Swarm$/d' parts/p$i.lean >> all.lean; done
echo "end Swarm" >> all.lean
python3 /home/user/open-math-swarm/cloud/leancheck.py --probe all.lean 2>&1 | grep -v "^Note\|^$\|^Hint" | sed 's#/home/user.*/all.lean#all#' | head -${LINES_MAX:-90}
