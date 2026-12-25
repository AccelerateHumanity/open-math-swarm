# explicit constant Z_2-tower: X_m = derived digraph with voltage 1 on every arc in Z/2^m
from sympy.matrices.normalforms import smith_normal_form as smith
import sympy as sp, networkx as nx
x=sp.symbols('x')
import sys, ast
A=ast.literal_eval(sys.argv[1]); P=int(sys.argv[2]) if len(sys.argv)>2 else 2
n=len(A)
print('charpoly X:',sp.factor(sp.Matrix(A).charpoly(x).as_expr()))
for m in range(0,4 if P==2 else 3):
    N=P**m; V=n*N
    B=sp.zeros(V)
    G=nx.MultiDiGraph()
    for v in range(n):
        for w in range(n):
            for g in range(N):
                B[v*N+g, w*N+(g+1)%N]+=A[v][w]
                for _ in range(A[v][w]): G.add_edge(v*N+g, w*N+(g+1)%N)
    sc=nx.is_strongly_connected(G)
    cp=B.charpoly(x).as_expr()
    a=0; c=sp.Poly(cp,x)
    while c.eval(1)==0: c=sp.Poly(sp.div(c.as_expr(),x-1,x)[0],x); a+=1
    b=V-(sp.eye(V)-B).rank()
    snf=smith(sp.eye(V)-B, domain=sp.ZZ)
    print(f"m={m} vertices={V} strongly_connected={sc} a={a} b={b} defect={a-b} SNF diag={[snf[i,i] for i in range(V)]}")
