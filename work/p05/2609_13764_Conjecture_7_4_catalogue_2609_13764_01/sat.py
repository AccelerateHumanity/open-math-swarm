# lazy SAT: x[g][v] = even value 2v in gap g. Order encodings for "point of column g lies in value range" and "row in column range".
import sys,random,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def find_occ(s,limit=100000):
    n=len(s);O=[]
    for i in range(n):
        b=s[i];
        # scan right, tracking a (max below b), with minimal above
        L=-1;Lp=-1;H=10**9;Hp=-1
        for l in range(i+1,n):
            c=s[l]
            if c>b:
                if c<H:
                    if L>=0 and Hp>=0 and Lp<Hp: O.append((i,Lp,Hp,l))
                    H=c;Hp=l
            elif c>L: L=c;Lp=l
    return O
def solve(pi,tmax=600,verbose=False,rnd=0):
    m=len(pi);k=m-1;n=2*m-1
    if m==1: return []
    # vars: x[g][v]; order vars: le[g][v] = value(col g)<=v ; pe[v][g]= pos(row v)<=g   (g,v in 0..k-1)
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    x=[[nv() for v in range(k)] for g in range(k)]
    le=[[nv() for v in range(k)] for g in range(k)]; pe=[[nv() for g in range(k)] for v in range(k)]
    S=Solver(name='cadical153' if False else 'glucose4')
    for g in range(k):
        S.add_clause([le[g][k-1]]);S.add_clause([pe[g][k-1]])
        for v in range(k-1): S.add_clause([-le[g][v],le[g][v+1]]);S.add_clause([-pe[g][v],pe[g][v+1]])
    for g in range(k):
        for v in range(k):
            a=[le[g][v]]+([-le[g][v-1]] if v else []); b=[pe[v][g]]+([-pe[v][g-1]] if g else [])
            for y in (a,b):
                for z in y: S.add_clause([-x[g][v],z])
                S.add_clause([x[g][v]]+[-z for z in y])
    odd=[2*q-1 for q in pi]; t0=time.time(); it=0; rng=random.Random(rnd)
    while True:
        if time.time()-t0>tmax: return 'timeout'
        if not S.solve(): return None
        it+=1; M=set(l for l in S.get_model() if l>0)
        rho=[next(v for v in range(k) if x[g][v] in M) for g in range(k)]
        s=[0]*n
        for i in range(m): s[2*i]=odd[i]
        for g in range(k): s[2*g+1]=2*(rho[g]+1)
        O=find_occ(s)
        if verbose and it%200==0: print(it,len(O),round(time.time()-t0),flush=True)
        if not O: return [r+1 for r in rho]
        for (i,j,h,l) in O:
            # clause: some selected even moves, or some even point enters the rectangle
            # weakest sound reason: selected evens at place + no even in columns (i,l) with value in (a,d)
            cl=[]
            for t in (i,j,h,l):
                if t%2: cl.append(-x[t//2][rho[t//2]])
            a,d=s[j],s[h]
            # a point of odd column t (even index g=t//2) strictly inside: value even in (a,d)
            vs=[v for v in range(k) if a<2*(v+1)<d and 2*(v+1) not in (s[i],s[l])]
            gs=[t//2 for t in range(i+1,l) if t%2 and t not in (j,h)]
            for g in gs:
                for v in vs: cl.append(x[g][v])
            S.add_clause(cl)
def fam(name,m):
    if name=='bitrev':
        b=(m-1).bit_length(); q=[int(format(i,'0%db'%b)[::-1],2) for i in range(1<<b)]; q=[v for v in q if v<m]; return [v+1 for v in q]
    if name=='revbit': return fam('bitrev',m)[::-1]
    if name=='gold':
        z=[(i*0.6180339887498949)%1 for i in range(m)]
    if name=='goldrev': z=[-((i*0.6180339887498949)%1) for i in range(m)]
    if name=='sq2': z=[(i*0.41421356237)%1 for i in range(m)]
    if name=='sq2rev': z=[-((i*0.41421356237)%1) for i in range(m)]
    if name=='swap21': return [i+2 if i%2==0 else i for i in range(m)] if m%2==0 else None
    if name.startswith('rand'): r=random.Random(int(name[4:]));q=list(range(1,m+1));r.shuffle(q);return q
    o=sorted(range(m),key=lambda i:z[i]);p=[0]*m
    for r,i in enumerate(o): p[i]=r+1
    return p
if __name__=='__main__':
    for m in map(int,sys.argv[2].split(',')):
        for f in sys.argv[1].split(','):
            p=fam(f,m)
            if p is None: continue
            t=time.time(); r=solve(p,float(sys.argv[3])); 
            print(m,f,'UNSAT !!! %s'%p if r is None else (r if r=='timeout' else 'ok'),round(time.time()-t,1),flush=True)
            if r and r!='timeout':
                s=[]
                for i in range(m):
                    s.append(2*p[i]-1)
                    if i<m-1: s.append(2*r[i])
                assert sorted(s)==list(range(1,2*m)) and not find_occ(s)
