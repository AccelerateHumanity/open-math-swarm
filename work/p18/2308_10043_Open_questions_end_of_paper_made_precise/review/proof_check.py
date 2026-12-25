# Independent recheck of the key facts of the proof (own code, not taken from search.py).
from math import isqrt
from sympy import primerange, factorint, symbols, expand
def sq(n): r=isqrt(n); return r if r*r==n else None
# 1. symbolic identities
p,a,b,vx,vy,q,s,t=symbols('p a b vx vy q s t')
A=vx*a+3*vy*b; B=vx*b+p*vy*a; X=p*a*a+3*b*b; Y=2*a*b; d=3*p
v2x=vx**2+d*vy**2; v2y=2*vx*vy
assert expand(v2x*X+d*v2y*Y-(p*A**2+3*B**2))==0
assert expand(v2x*Y+v2y*X-2*A*B)==0
assert expand(p*A**2-3*B**2-(p*a*a-3*b*b)*(vx**2-d*vy**2))==0
l2=(3*q-1)*t-s; l3=(3*q-1)*l2-t
assert expand(l3-s-3*q*((3*q-2)*t-s))==0
# 2. L_n: residues mod 3q, monotone, never a power of 3 for n>=1
def pow3(n):
    while n%3==0: n//=3
    return n==1
for b0 in range(1,400):
    Q=1+4*b0*b0; assert Q%3
    L=[1,3*Q]
    while len(L)<60: L.append((3*Q-1)*L[-1]-L[-2])
    for n,v in enumerate(L):
        assert v%(3*Q)==[1,0,3*Q-1][n%3]
        assert n==0 or (v>L[n-1] and not pow3(v))
# 3. brute force pa^2-3b^2=1 for all p<=300, 3p nonsquare: b values are b0*L_m; <=1 power of 3
hits=0
for P in range(2,301):
    if sq(3*P): continue
    bs=[bb for bb in range(1,60001) if (3*bb*bb+1)%P==0 and sq((3*bb*bb+1)//P)]
    if not bs: continue
    hits+=1; Q=1+4*bs[0]**2; seq=[1,3*Q]
    while bs[0]*seq[-1]<=60000: seq.append((3*Q-1)*seq[-1]-seq[-2])
    assert bs==[bs[0]*l for l in seq if bs[0]*l<=60000],(P,bs)
    assert sum(map(pow3,bs))<=1
print("coefficients P<=300 with solutions, all matching b0*L_m:",hits)
# 4. brute force of the original equation, all y<=6
tot={}
for P in primerange(5,20000):
    if P%3!=1: continue
    for x in range(0,41):
        for y in range(0,7):
            z=sq(P*3**x+P**y)
            if z is not None: tot.setdefault(P,[]).append((x,y,z))
for P,S in tot.items():
    assert len(S)<=2
    for x,y,z in S:
        assert y in(0,1)
        assert (P+2==3**x and z==P+1) if y==0 else (x%2==1 and z%P==0 and 3**x+1==P*(z//P)**2)
print("p<20000,x<=40,y<=6:",tot)
# 5. for each odd x the squarefree part of 3^x+1; is it a prime?
seen={}
for x in range(1,100,2):
    f=factorint(3**x+1); o=[r for r,e in f.items() if e%2]
    if len(o)==1 and o[0]%3==1: assert o[0] not in seen; seen[o[0]]=x
print("odd x<100, prime squarefree part:",[(x,r) for r,x in seen.items()])
