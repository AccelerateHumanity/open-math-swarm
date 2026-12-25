# full-K survivors as pairs of switch vectors; summary by (vector placement1 | placement2)
import sys
from collections import Counter
m=int(sys.argv[1]); r=int(sys.argv[2]); L=2*m
def vec(pat,pl):  # placement: X = evens u {c_i : i%2==pl}
    # C direction: red goes X->Y. c0c1 red. if even c in X direction is increasing, else decreasing
    s=[]
    d=1 if pl==0 else -1
    for t in range(L):
        # track: p_j -> c_{t - d*j}
        col=[]
        for j in range(2*r+1):
            i=(t-d*j)%L
            cX=(i%2==pl); pX=(j%2==0)
            if cX==pX: col=None;break
            red=pat[j][i]=='R'
            out= red if pX else not red
            col.append(out)
        if col is None: continue
        k=0
        while k<len(col) and not col[k]: k+=1
        assert all(col[k:]),(pat,pl,t,col)
        s.append(k)
    if d<0: s=s[::-1]
    return min(tuple(s[i:]+s[:i]) for i in range(m))
S=Counter()
for l in open(sys.argv[3]):
    if l[0].isdigit():
        pat=l.split()[1:]
        a,b=vec(pat,0),vec(pat,1)
        S[tuple(sorted((a,b)))]+=1
print(len(S)); 
for k in sorted(S): print(*k)
