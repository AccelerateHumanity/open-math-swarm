# CP-SAT search: a,b in S_m (minimum = decreasing arrangement), three position blocks {i,i+1} and three value
# pairs {t-1,t}, both a and b minimal in their double coset, a<=b, such that the graph
# "column swap k and value swap l cannot both be applied to a below b" is an induced 6-cycle.
# N(n,t)=#{first n entries >= t};  D=N_a-N_b >= 0 is Bruhat order.
import sys
from ortools.sat.python import cp_model
m=int(sys.argv[1]); T=float(sys.argv[2])
M=cp_model.CpModel(); r=range(m)
def perm(nm):
    X=[[M.NewBoolVar(f'{nm}{i}_{v}') for v in r] for i in r]
    for i in r: M.AddExactlyOne(X[i]); M.AddExactlyOne(X[j][i] for j in r)
    # G[i][t]=1 iff entry i >= t ; N[n][t]
    G=[[sum(X[i][v] for v in range(t,m)) for t in range(m+1)] for i in r]
    N=[[sum(X[i][v] for i in range(n) for v in range(t,m)) for t in range(m+1)] for n in range(m+1)]
    return X,G,N
Xa,Ga,Na=perm('a'); Xb,Gb,Nb=perm('b')
D={}
for n in range(1,m):
    for t in range(1,m):
        d=M.NewIntVar(0,m,f'D{n}_{t}'); M.Add(d==Na[n][t]-Nb[n][t]); D[n,t]=d
# column n (1<=n<=m-1): swap of 0-based positions n-1,n ; row t (1<=t<=m-1): swap of values t-1,t
def P(X,t,n): return sum(X[i][t] for i in range(n))      # value t in first n positions
C=[[M.NewBoolVar(f'C{k}_{n}') for n in range(m)] for k in range(3)]
R=[[M.NewBoolVar(f'R{k}_{t}') for t in range(m)] for k in range(3)]
for Z in (C,R):
    for k in range(3): M.AddExactlyOne(Z[k][1:]); M.Add(Z[k][0]==0)
for k in range(2): M.Add(sum(n*C[k][n] for n in r)+2<=sum(n*C[k+1][n] for n in r))
for k in range(3):
    for l in range(k): 
        dif=sum(t*R[k][t] for t in r)-sum(t*R[l][t] for t in r); s=M.NewBoolVar('')
        M.Add(dif>=2).OnlyEnforceIf(s); M.Add(dif<=-2).OnlyEnforceIf(s.Not())
for k in range(3):
    for n in range(1,m):
        for G in (Ga,Gb):
            for t in range(1,m): M.Add(G[n-1][t]>=G[n][t]).OnlyEnforceIf(C[k][n])
        for t in range(1,m): M.Add(D[n,t]>=Ga[n-1][t]-Ga[n][t]).OnlyEnforceIf(C[k][n])
    for t in range(1,m):
        for X in (Xa,Xb):
            for n in range(1,m): M.Add(P(X,t,n)>=P(X,t-1,n)).OnlyEnforceIf(R[k][t])
        for n in range(1,m): M.Add(D[n,t]>=P(Xa,t,n)-P(Xa,t-1,n)).OnlyEnforceIf(R[k][t])
for k in range(3):
    for l in range(3):
        for n in range(1,m):
            for t in range(1,m):
                e=[C[k][n],R[l][t]]
                if k!=l: # conflict: proper crossing with D=1
                    M.Add(D[n,t]==1).OnlyEnforceIf(e)
                    if n<2 or n>m-2 or t<2 or t>m-2: M.AddBoolOr([C[k][n].Not(),R[l][t].Not()]);continue
                    M.Add(sum(Xa[n-1][v] for v in range(t+1,m))==1).OnlyEnforceIf(e)
                    M.Add(sum(Xa[n][v] for v in range(0,t-1))==1).OnlyEnforceIf(e)
                    M.Add(P(Xa,t,n-1)==1).OnlyEnforceIf(e); M.Add(P(Xa,t-1,n+1)==0).OnlyEnforceIf(e)
                else:
                    M.Add(D[n,t]>=(Ga[n-1][t]-Ga[n][t])+(P(Xa,t,n)-P(Xa,t-1,n))).OnlyEnforceIf(e)
                    M.Add(D[n,t]>=Xa[n][t]+Xa[n-1][t-1]).OnlyEnforceIf(e) # shared entry: the combined swap also lowers the corner
M.Minimize(sum(D.values())); S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=T; S.parameters.num_workers=int(sys.argv[3]) if len(sys.argv)>3 else 2
st=S.Solve(M); print(m,S.StatusName(st),round(S.WallTime(),1),flush=True)
if st in (2,4):
    print('sumD',S.ObjectiveValue());print('a=',[next(v for v in r if S.Value(Xa[i][v])) for i in r]);print('b=',[next(v for v in r if S.Value(Xb[i][v])) for i in r])
    print('columns',[next(n for n in r if S.Value(C[k][n])) for k in range(3)],'rows',[next(n for n in r if S.Value(R[k][n])) for k in range(3)])
