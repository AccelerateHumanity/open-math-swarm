# (a) exact check of the Q8 facts used in the write-up; (b) random large simple loops, n=3 and n=6:
# product = +-I iff the three colour counts have equal parity, trace 0 otherwise.
import random, sympy as sp
w=sp.Rational(-1,2)+sp.sqrt(3)/2*sp.I; I=sp.I
s=lambda M:M.applyfunc(lambda e:sp.simplify(sp.expand_complex(e)))
a=sp.Matrix([[I*w,0],[0,1/(I*w)]]); b=sp.Matrix([[I*w,-I*w-I/w],[0,1/(I*w)]]); g=sp.Matrix([[1/(I*w),0],[-I*w-I/w,I*w]])
A1=s(a.inv()*g); A2=s(a.inv()*b.inv()); q0=s(A1*A2); q1=s(A1*q0*A1.inv()); q2=s(A1*q1*A1.inv())
print('tr A1',s(sp.Matrix([A1.trace()]))[0],'A1^3',s(A1**3).tolist(),'q0^2',s(q0*q0).tolist(),'tr q0q1',s(sp.Matrix([(q0*q1).trace()]))[0],
 'q2=+-q0q1:', s(q2-q0*q1)==sp.zeros(2) , s(q2+q0*q1)==sp.zeros(2))
p=next(q for q in range(10**9+1-(10**9)%12,2*10**9,12) if sp.isprime(q))
z=next(pow(t,(p-1)//12,p) for t in range(2,99) if pow(pow(t,(p-1)//12,p),6,p)==p-1 and pow(pow(t,(p-1)//12,p),4,p)!=1)
i=pow(z,3,p)
def conn(w):
    u=i*w%p; v=pow(u,-1,p); t=(-i*w-i*pow(w,-1,p))%p
    al=(u,0,0,v); be=(u,t,0,v); ga=(v,0,t,u); inv=lambda m:(m[3],-m[1]%p,-m[2]%p,m[0])
    return {(1,0):inv(ga),(0,1):al,(-1,1):be,(-1,0):ga,(0,-1):inv(al),(1,-1):inv(be)}
C=[conn(pow(z,4,p)),conn(pow(z,8,p)),conn(pow(z,2,p)),conn(pow(z,10,p))]
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def loop(S):
    nx={}
    for x,y in S:
        for k in range(6):
            # the edge from corner k to corner k+1 separates (x,y) from its neighbour U[k]
            if (x+U[k][0],y+U[k][1]) not in S:
                cx,cy=x-y,x+2*y; P=(cx+U[k][0],cy+U[k][1]); Q=(cx+U[(k+1)%6][0],cy+U[(k+1)%6][1]); nx[P]=Q
    v0=v=next(iter(nx)); d=[]
    while True:
        q=nx[v]; d.append((q[0]-v[0],q[1]-v[1])); v=q
        if v==v0: break
    return d if len(d)==len(nx) else None
random.seed(1); cnt={}; mx=0
for trial in range(6000):
    n=random.choice([4,8,15,30,60,120]); S={(0,0)}; D=random.choice([U,U[:3],[(1,0),(-1,0),(0,1)]]); last=(0,0)
    tries=0
    while len(S)<n and tries<20*n:
        tries+=1; c=last if random.random()<.6 else random.choice(list(S)); e=random.choice(D); q=(c[0]+e[0],c[1]+e[1])
        if q in S: last=q; continue
        nb=[(q[0]+e[0],q[1]+e[1]) in S for e in U]
        if sum(nb[k]!=nb[k-1] for k in range(6))==2: S.add(q); last=q     # keeps the region simply connected
    d=loop(S); assert d is not None; mx=max(mx,len(S))
    N=[0,0,0]
    for x,y in S: N[(x-y)%3]+=1
    eq=len({t%2 for t in N})==1
    for M in C:
        P=(1,0,0,1)
        for e in d:
            m=M[e]; P=((m[0]*P[0]+m[1]*P[2])%p,(m[0]*P[1]+m[1]*P[3])%p,(m[2]*P[0]+m[3]*P[2])%p,(m[2]*P[1]+m[3]*P[3])%p)
        pm={(1,0,0,1):1,(p-1,0,0,p-1):-1}.get(P,0)
        assert (pm!=0)==eq and (pm or (P[0]+P[3])%p==0)
    cnt[pm]=cnt.get(pm,0)+1
print('loops',sum(cnt.values()),'largest region',mx,'counts by sign',cnt)
