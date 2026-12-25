cd /home/user/open-math-swarm/work/p01/2609_05058_Conjecture_1_7_catalogue_2609_05058_04
python3 - <<'P'
a=open('dev/A.lean').read()
open('solution.lean','w').write(a.replace("\nend Swarm\n",open('dev/B.lean').read()+open('dev/C.lean').read()+"\nend Swarm\n"))
P
timeout 590 python3 /home/user/open-math-swarm/cloud/leancheck.py --probe solution.lean 2>&1 | grep -v linter | sed "s#/home.*/solution.lean#S#" | grep -A${1:-28} "error" | head -${2:-220}
