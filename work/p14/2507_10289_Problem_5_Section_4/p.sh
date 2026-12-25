python3 /home/user/open-math-swarm/cloud/leancheck.py --probe $PWD/$1.lean 2>&1 | grep -v "^- \|agent-proxy" | cut -c1-600 | grep -v "^$" | head -${2:-120}
