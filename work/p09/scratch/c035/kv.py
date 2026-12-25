# numerical Kawamata-Viehweg for rank-4 matroids: D = a*alpha - sum b_G x_G (G rank 2,3). -chi(-D)=chi(K+D) by HRR on iterated blow-up formula
import itertools as I, sys, random, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Q
def flats(E,rank):
    fl={1:set(),2:set(),3:set()}
    for r in (1,2,3):
        for B in I.combinations(E,r):
            if rank(B)==r: fl[r].add(frozenset(e for e in E if rank(B+(e,))==r))
    return fl
def gf2rank(V):
    def rk(B):
        s={0}
        r=0
        for b in B:
            if V[b] not in s: s|={x^V[b] for x in s}; r+=1
        return r
    return rk
C3=lambda n:n*(n-1)*(n-2)//6
class Mat:
    def __init__(s,E,rk):
        s.E=E; s.f=flats(E,rk); s.L=sorted(s.f[2],key=sorted); s.P=sorted(s.f[3],key=sorted); s.pt=sorted(s.f[1],key=sorted)
        s.on={l:[p for p in s.P if l<p] for l in s.L}
        s.flags=[]
        for a in [None]+s.pt:
            for l in [None]+s.L:
                if a and l and not a<l: continue
                for p in [None]+s.P:
                    if p and ((a and not a<p) or (l and not l<p)): continue
                    s.flags.append([x for x in (a,l,p) if x])
        s.all=s.pt+s.L+s.P
        s.A={G:np.array([1. if e in G else 0. for e in E]) for G in s.all}
    def chi(s,a,b): # chi(K+D)
        d=a-4; t=C3(d+3)-sum(C3(b[p]) for p in s.P)
        for l in s.L:
            k=len(s.on[l])-1; w=d-sum(b[p]-2 for p in s.on[l])+1
            t-=sum((j+1)*(j*k+w) for j in range(b[l]-1))
        return t
    def cube(s,a,b): # D^3
        t=a**3-sum(b[p]**3 for p in s.P)
        for l in s.L:
            # E^3=-deg N=2(t-1), H.E^2=-1: (L-nE)^3 = L^3+3n^2 L.E^2 - n^3E^3
            k=len(s.on[l])-1; w=a-sum(b[p] for p in s.on[l]); n=b[l]
            t+= -3*n*n*w - 2*k*n**3
        return t
    def nef(s,a,b,flags=None):
        for F in (flags or s.flags):
            Aeq=[np.ones(len(s.E))]; be=[a]; Au=[];bu=[]
            for G in s.all:
                if G in F: Aeq.append(s.A[G]); be.append(b.get(G,0))
                elif all(G<x or x<G for x in F): Au.append(-s.A[G]); bu.append(-b.get(G,0))
            r=linprog(np.zeros(len(s.E)),A_ub=Au or None,b_ub=bu or None,A_eq=Aeq,b_eq=be,bounds=(None,None),method='highs')
            if r.status!=0: return False
        return True
def mats():
    yield 'PG(3,2)',Mat(range(15),gf2rank(list(range(1,16))))
    yield 'AG(3,2)',Mat(range(8),gf2rank([8+i for i in range(8)]))
    yield 'F7+1',Mat(range(8),gf2rank([1,2,3,4,5,6,7,8]))
    yield 'cone',Mat(range(9),gf2rank([1,2,3,4,5,6,7,8,9]))
    ch={frozenset(x) for x in ((0,1,2,3),(0,1,4,5),(2,3,4,5),(2,3,6,7),(4,5,6,7))}
    ch={frozenset(x) for x in ((0,1,2,3),(0,1,4,5),(2,3,4,5),(2,3,6,7),(0,1,6,7))}
    yield 'Vamos',Mat(range(8),lambda B:3 if frozenset(B) in ch else min(4,len(set(B))) if len(set(B))<=4 else 4)
if __name__=='__main__':
    for name,M in mats():
        print(name,len(M.L),len(M.P),len(M.flags),flush=True)
        # classes of flats by size and rank
        cls=sorted({(2,len(l)) for l in M.L}|{(3,len(p)) for p in M.P})
        reps={}
        for F in M.flags: reps.setdefault(tuple(len(x) for x in F),[]).append(F)
        bad=[];n=0;best=[]
        A=30 if len(cls)<=2 else 12
        for a in range(1,A):
            for v in I.product(range(0,a+1),repeat=len(cls)):
                dd=dict(zip(cls,v)); b={G:dd[(2,len(G))] for G in M.L}|{G:dd[(3,len(G))] for G in M.P}
                c=M.chi(a,b)
                if c>=0: continue
                if M.cube(a,b)<=0: continue
                n+=1
                if M.nef(a,b): print('COUNTEREXAMPLE',name,a,dd,'chi(K+D)=',c,'D^3=',M.cube(a,b),flush=True); bad.append(a)
                if len(bad)>5 or n>400: break
            if len(bad)>5 or n>400: break
        print('candidates tested',n,'bad',len(bad),flush=True)
