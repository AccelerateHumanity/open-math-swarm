# independent check: literal transcription of the Lean definitions (rows to 11); breadth facts for all permutations, n<=7
from itertools import combinations, permutations
def pats(s,k): return {tuple(sum(y<=x for y in c) for x in c) for c in combinations(s,k)}
def dens(s): return sum(len(pats(s,k)) for k in range(len(s)+1))
def br(s): return min(abs(i-j)+abs(s[i]-s[j]) for i in range(len(s)) for j in range(i))
row=[3,1,2]
for n in range(4,12):
    best=[n]+row; db=dens(best)
    for i in range(n):
        ins=row[:i]+[n]+row[i:]
        for r in range(n):
            s=ins[r:]+ins[:r]; d=dens(s)
            if d>db or (d==db and s<best): best,db=s,d
    row=best; print(n,row,db,len(pats(row,n-2)))
for n in range(2,8):
    ok=True
    for s in permutations(range(1,n+1)):
        b=br(s); full=len(pats(s,n-2))==n*(n-1)//2
        if n>=4: ok&=(full==(b>=4))
        if b<=3: ok&=8*dens(s)<=7*2**n
        if b==2: ok&=4*dens(s)<=3*2**n
    print("facts",n,ok)
