#!/bin/bash
# usage: ck.sh part1 part2 ... ; assembles defs + parts and probes
D=/home/user/open-math-swarm/work/p01/2610_20146_Conjecture_3_3_conj_main_catalogue_id_2610_20146_02
O=$D/probe_$$.lean
python3 - "$O" "$D" "$@" <<'PY'
import sys
o,d,*ps=sys.argv[1:]
s=open(d+'/defs.lean').read()
i=s.rindex("end\n\nend Swarm")
body=s[:i]+"\n".join(open(f"{d}/{p}.lean").read() for p in ps)+"\n"+s[i:]
open(o,'w').write(body)
PY
python3 /home/user/open-math-swarm/cloud/leancheck.py --probe $O 2>&1 | sed 's/^.*probe_[0-9]*.lean://' | grep -v "agent-proxy\|palomar\|zenodo\|README.md for per" > /tmp/ck_$$.txt
python3 - $O /tmp/ck_$$.txt <<'PY'
import sys,re
t=open(sys.argv[2]).read()
# drop linter warnings
bl=re.split(r'\n(?=\d+:\d+: )',t)
bl=[b for b in bl if 'warning' not in b.split('\n')[0] or 'sorry' in b]
L=open(sys.argv[1]).read().split('\n')
out=[]
for b in bl:
    m=re.match(r'(\d+):',b)
    if m: b='>>> '+L[int(m[1])-1]+'\n'+b
    out.append(b[:1800])
print('\n'.join(out)[:14000])
PY
cp /tmp/ck_$$.txt /root/lab/tmp/last_ck.txt; cp $O /root/lab/tmp/last.lean; rm -f $O /tmp/ck_$$.txt
