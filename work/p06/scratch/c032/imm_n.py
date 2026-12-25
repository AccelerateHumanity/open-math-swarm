import sys
sys.argv=['x','none','0']
exec(open('/home/user/open-math-swarm/work/p06/scratch/c032/imm.py').read().split("if __name__")[0])
import sympy as sp
f,d,k=giam_imm((3,3,3,3),(2,1))
def coef(v): return f.get(tuple(sorted([x for x in v if x>0],reverse=True)),0)
def npos(M):
    cp=sp.Matrix(M).charpoly(sp.Symbol('t')).all_coeffs()
    cs=[c for c in cp if c!=0]
    return sum(1 for a,b in zip(cs,cs[1:]) if a*b<0)
for n in range(4,13):
    fails=[]
    for a in partitions(d-2):
        if len(a)>n: continue
        alpha=list(a)+[0]*(n-len(a))
        Q=[[coef([alpha[t]+(t==i)+(t==j) for t in range(n)]) for j in range(n)] for i in range(n)]
        if npos(Q)>1: fails.append(a)
    print(n,fails,flush=True)
alpha=[4,3,2,1,0,0]
Q=[[coef([alpha[t]+(t==i)+(t==j) for t in range(6)]) for j in range(6)] for i in range(6)]
print(sp.Matrix(Q)); print(sp.Matrix(Q).charpoly().as_expr())
