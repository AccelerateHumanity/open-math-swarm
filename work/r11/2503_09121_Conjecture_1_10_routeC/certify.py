# For each pair (A,B) listed (hex bitmasks, lines "BAD A=.. B=.."), find row weights y>=0 on B with
# sum y <= 5/2 and sum_{s in A+B} min(1, sum_{b: s-b in A} y_b) >= |A|+|B|-1, verified in exact rationals.
import sys
from fractions import Fraction as Fr
from lp import Y
def bits(x): return [i for i in range(64) if x>>i&1]
def check(A,B,y):
    SA=set(A); S={a+b for a in A for b in B}
    cov=sum(min(Fr(1),sum((y[b] for b in B if s-b in SA),Fr(0))) for s in S)
    return all(v>=0 for v in y.values()) and sum(y.values())<=Fr(5,2) and cov>=len(A)+len(B)-1
ok=fail=0; worst=Fr(0)
for line in open(sys.argv[1]):
    if not line.startswith('BAD'): continue
    a,b=line.split()[1:3]; A=bits(int(a[2:],16)); B=bits(int(b[2:],16))
    v,y=Y(A,B); done=False
    for den in (6,12,30,60,420,2520,27720):
        yy={k:Fr(val).limit_denominator(den) for k,val in y.items()}
        yy={k:max(Fr(0),t) for k,t in yy.items()}
        if check(A,B,yy): done=True; worst=max(worst,sum(yy.values())); break
    if done: ok+=1
    else: fail+=1; print("UNCERTIFIED",A,B,v,flush=True)
print(sys.argv[1],"certified",ok,"failed",fail,"max certified weight",worst)
