"""Independent recheck of the proof: parses the witnesses out of solution.lean and recomputes everything."""
import re,sys,os
from math import gcd
here=os.path.dirname(os.path.abspath(__file__))
s=open(os.path.join(here,'..','solution.lean')).read()
def nonrep(a,b,n):          # direct: run over every x>=0 with ax<=n
    return all((n-a*x)%b or gcd(x,(n-a*x)//b)!=1 for x in range(n//a+1))
def ok(a,b,m,u,v,brute):
    n=(m-1)*a*b+a*u+b*v
    r=0<=u<b and 0<=v<a and m>=1 and n>=4*(a*b-a-b) and all(gcd(u+k*b,v+(m-1-k)*a)!=1 for k in range(m))
    return r and (not brute or nonrep(a,b,n))
W={}
for t in re.findall(r'exact wit (\d+) (\d+) (\d+) (\d+) (\d+) ',s):
    a,b,m,u,v=map(int,t); assert (a,b) not in W; W[a,b]=(m,u,v)
fam={}
for t in re.findall(r'by_cases hb : (\d+) ≤ b\s+· apply wit (\d+) b (\d+) \((\d+) \* b % (\d+)\) (\d+) hc',s):
    L,a,m,c,L2,v=map(int,t); assert L==L2; fam[a]=(m,c,L,v)
print('families',fam); assert sorted(fam)==list(range(3,15))
need={(a,b) for a in range(3,15) for b in range(a+1,fam[a][2]) if gcd(a,b)==1}|{(a,b) for a in range(15,25) for b in range(a+1,25) if gcd(a,b)==1}
assert need==set(W); print('finite pairs',len(W)); assert all(ok(a,b,*W[a,b],True) for a,b in W)
# families, for ALL b: common prime depends only on b mod L; bound n>=4f holds for all b iff m>=5 or v>=a-4 (m=4)
def pf(n):  # prime divisors; for n = 0 every prime divides, small ones suffice
    return [p for p in range(2,(n or 13)+1) if n%p==0 and all(p%q for q in range(2,p))]
for a,(m,c,L,v) in fam.items():
    assert v<a and (m>=5 or (m==4 and v>=a-4))
    ps=[]
    for k in range(m):
        y=v+(m-1-k)*a
        g=[p for p in pf(y) if L%p==0 and (c+k)%p==0]; assert g,(a,k); ps.append(g[0])
    print(a,'m',m,'v',v,'c',c,'L',L,'primes',ps,'y',[v+(m-1-k)*a for k in range(m)])
for k,d in enumerate((2,5,2,3,2)): assert 30%d==0 and (24+k)%d==0 and (6-k)%d==0
# full rule
def wit(a,b):
    if a==2: return 2,b-1,0
    if (a,b) in W: return W[a,b]
    if a<15: m,c,L,v=fam[a]; return m,c*b%L,v
    return 5,24*b%30,2*a%30
cnt=0
for b in range(3,1501):
    for a in range(2,b):
        if gcd(a,b)==1:
            cnt+=1; assert ok(a,b,*wit(a,b),b<=150),(a,b)
print('pairs a<b<=1500 ok',cnt,'(brute nonrep for b<=150)')
# definition-only check, no use of the lemma: search down from a generous bound for a nonrep >=4f
mn=None
for b in range(3,41):
    for a in range(2,b):
        if gcd(a,b)==1:
            f=a*b-a-b; g=max(n for n in range(4*f,9*a*b+200) if nonrep(a,b,n))
            r=(g/f,a,b,g); mn=min(mn,r) if mn else r
print('min of (largest nonrep found up to 9ab+200)/f, b<=40:',mn)
print('paper value g(5,7)=156 check:',max(n for n in range(1,3000) if nonrep(5,7,n)))
