import os
H=os.path.dirname(os.path.abspath(__file__))
T={}
for line in open(H+'/certificates.txt'):
    v,a,b,c,*p=map(int,line.split())
    code=0
    for i in reversed(range(v-1)):
        s=(p[i+1]-p[i])%v
        code=code*6+[1,6,18,v-1,v-6,v-18].index(s)
    T.setdefault(v,{}).setdefault(b,[]).append((c,code))
o=open(H+'/head.lean').read()
for v in (47,49,59):
    o+=f"\n/-- Certificates for `v = {v}`: row `b`, column `c` (both from 1) codes a path. -/\ndef table{v} : List (List ℕ) := [\n"
    rows=[]
    for b in range(1,v-2):
        r=sorted(T[v][b]); assert [c for c,_ in r]==list(range(1,v-1-b))
        rows.append("  ["+",\n   ".join(str(x) for _,x in r)+"]")
    o+=",\n".join(rows)+"]\n"
o+=open(H+'/tail.lean').read()
open(H+'/solution.lean','w').write(o)
