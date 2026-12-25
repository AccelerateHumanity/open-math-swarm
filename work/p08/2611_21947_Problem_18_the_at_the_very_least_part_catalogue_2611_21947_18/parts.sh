D=$(dirname "$0"); P=/root/lab/tmp/p18parts; mkdir -p $P; python3 - <<'E'
D='/home/user/open-math-swarm/work/p08/2611_21947_Problem_18_the_at_the_very_least_part_catalogue_2611_21947_18/'
import re
head='import Mathlib\nnamespace Swarm\n'+open(D+'head.lean').read()
core=open(D+'core.lean').read(); i=core.index('lemma core'); j=core.index(': False := by',i)
cs=core[i:j]+': False := by sorry\n'
g=open(D+'geo.lean').read()
a,rest=g.split('/-! ### Centroids -/'); b,c=rest.split('/-! ### The body -/')
P='/root/lab/tmp/p18parts/'
open(P+'a.lean','w').write(head+cs+a+'\nend Swarm\n')
open(P+'b.lean','w').write(head+b+'\nend Swarm\n')
def stub(t):
    out=[]
    for blk in re.split(r'\n(?=lemma |/--|def |noncomputable|open )',t):
        if 'lemma ' in blk:
            m=re.search(r':= by\n|:=\n',blk); blk=blk[:m.start()]+':= by sorry\n'
        out.append(blk)
    return '\n'.join(out)
open(P+'c.lean','w').write(head+cs+stub(a)+stub(b)+c)
E
for x in $*; do python3 /home/user/open-math-swarm/cloud/leancheck.py --probe $P/$x.lean > $P/$x.out 2>&1; echo == $x; grep  "error\|PROBE" -A14 $P/$x.out | grep -v "declaration uses" | cut -c1-300 | head -70; done
