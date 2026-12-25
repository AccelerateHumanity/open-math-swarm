#!/bin/bash
# usage: probe.sh files... ; concatenates and probes
cd "$(dirname "$0")"; cat "$@" > p_all.lean; echo "end Swarm" >> p_all.lean
python3 /home/user/open-math-swarm/cloud/leancheck.py --probe p_all.lean 2>&1 | sed 's#/home/user.*p_all.lean#P#' | head -${LINES_MAX:-150}
