"""Exhaustive count of irreducible FAT colorings, over ALL set partitions (no theory used), for
G_b (b>=3), n=b-2: c,c'; y_0..y_{b-1} ~ c,c'; for j<n: path c-u_j-v_j-c' and triangle c,p_j,q_j.
Backtracking over restricted growth strings; the only pruning is k<=mindeg+1 (Prop 2.8 of the paper)."""
import sys
from fractions import Fraction as F
def graph(b):
    n=b-2; N=2+b+4*n; E=[]
    for i in range(b): E+=[(0,2+i),(1,2+i)]
    for j in range(n):
        u=2+b+4*j; v,p,q=u+1,u+2,u+3
        E+=[(0,u),(u,v),(v,1),(0,p),(0,q),(p,q)]
    return N,E
def fat(N,adj,col,k):
    a=None;be=None
    for v in range(N):
        cnt=[0]*k
        for w in adj[v]: cnt[col[w]]+=1
        d=len(adj[v])
        for i in range(k):
            r=F(cnt[i],d)
            if i==col[v]:
                if be is None: be=r
                elif be!=r: return False
            else:
                if a is None: a=r
                elif a!=r: return False
    return True
def count(N,E,prune=True):
    adj=[[] for _ in range(N)]
    for x,y in E: adj[x].append(y); adj[y].append(x)
    K=min(map(len,adj))+1 if prune else N
    out=[]; col=[0]*N
    def rec(i,k):
        if i==N:
            if fat(N,adj,col,k): out.append(tuple(col))
            return
        for c in range(min(k+1,K)):
            col[i]=c; rec(i+1,max(k,c+1))
    rec(1,1)
    def finer(p,q): # p refines q
        m={}
        return all(m.setdefault(p[i],q[i])==q[i] for i in range(N))
    irr=[q for q in out if not any(p!=q and finer(p,q) for p in out)]
    return len(irr),irr,len(out)
if __name__=="__main__":
    print("K2",count(2,[(0,1)],False)[0]); print("C6",count(6,[(i,(i+1)%6) for i in range(6)],False)[0])
    print("G_3 unpruned",count(*graph(3),False)[0])
    for b in (3,4): 
        r=count(*graph(b)); print("G_%d"%b,r)
