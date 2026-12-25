"""Own exact clique numbers of D(A5), D(S5), D(GL3(2)): all subgroups, exact branch and bound (Tomita colouring).
Isolated vertices are kept; no solver library."""
import sys
sys.setrecursionlimit(10000)
def mul(a,b): return tuple(a[i] for i in b)
def gen(gs,n):
    e=tuple(range(n)); S={e}; st=[e]
    while st:
        x=st.pop()
        for g in gs:
            y=mul(x,g)
            if y not in S: S.add(y); st.append(y)
    return frozenset(S)
def subs(G,n):
    C={gen([g],n) for g in G}; A=set(C); st=list(C)
    while st:
        H=st.pop()
        for c in C:
            if not c<=H:
                K=gen(list(H|c),n)
                if K not in A: A.add(K); st.append(K)
    return A
def omega(adj):
    n=len(adj); best=[0]
    def ex(P,size):
        col=[]; U=P; k=0
        while U:
            k+=1; Q=U
            while Q:
                b=Q&-Q; v=b.bit_length()-1; Q&=~b; U&=~b; Q&=~adj[v]; col.append((v,k))
        for v,k in reversed(col):
            if size+k<=best[0]: return
            if P&adj[v]: ex(P&adj[v],size+1)
            elif size+1>best[0]: best[0]=size+1
            P&=~(1<<v)
    ex((1<<n)-1,0); return best[0]
for nm,gs,n in (('A5',[(1,2,0,3,4),(1,2,3,4,0)],5),('GL3(2)',[(1,2,3,4,5,6,0),(0,2,1,6,4,5,3)],7),('S5',[(1,0,2,3,4),(1,2,3,4,0)],5)):
    G=gen(gs,n); L=sorted((H for H in subs(G,n) if 1<len(H)<len(G)),key=lambda H:(len(H),sorted(H)))
    adj=[0]*len(L)
    for i in range(len(L)):
        for j in range(i):
            if len(L[i])*len(L[j])//len(L[i]&L[j])!=len(G) and not any(L[i]<=M and L[j]<=M for M in L):
                adj[i]|=1<<j; adj[j]|=1<<i
    print(nm,len(G),'vertices',len(L),'edges',sum(a.bit_count() for a in adj)//2,flush=True); print('  clique number',omega(adj),flush=True)
