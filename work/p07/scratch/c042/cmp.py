import sys
from formulas import L
for fn in sys.argv[1:]:
    bad=0;n=0
    for l in open(fn):
        r=l.split()
        if len(r)<4 or not r[0].isdigit(): continue
        if r[2]=='FAIL': print('FAIL',r); continue
        f,d,k,p=map(int,r[:4]); n+=1
        if f<=2: continue
        if p!=L(f,d): bad+=1; print('MISMATCH f=%d d=%d computed p=%d formula %d k=%d'%(f,d,p,L(f,d),k))
    print(fn,n,'rows',bad,'mismatch')
