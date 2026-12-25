"""Check, with the labels used in solution.lean, that the exceptional unfoldings of Theorem 3.46 satisfy
the braid relations with the exact orders of the domain (orders of alternating products of w_0^J, w_0^K)."""
def mat(n,edges):
    M=[[1 if i==j else 2 for j in range(n)] for i in range(n)]
    for (i,j),m in edges.items(): M[i-1][j-1]=M[j-1][i-1]=m
    return M
chain=lambda c,m=3:{(a,b):m for a,b in zip(c,c[1:])}
E6=mat(6,{**chain([1,3,4,5,6]),(2,4):3}); E8=mat(8,{**chain([1,3,4,5,6,7,8]),(2,4):3})
F4=mat(4,{(1,2):3,(2,3):4,(3,4):3}); H3=mat(3,{(1,2):3,(2,3):5}); H4=mat(4,{(1,2):3,(2,3):3,(3,4):5})
D6=mat(6,{**chain([1,2,3,4,5]),(4,6):3}); I8=mat(2,{(1,2):8})
import math
def refl(M,v,i): # contragredient action on the fundamental chamber
    a=v[i]; return tuple(v[j]-a*(2 if i==j else -(math.sqrt(2) if M[i][j]==4 else 1 if M[i][j]==3 else 0)) for j in range(len(v)))
def down(M,v,J):
    ch=True
    while ch:
        ch=False
        for i in J:
            if v[i-1]>1e-9: v=refl(M,v,i-1);ch=True
    return v
def mu(M,J,K):
    n=len(M);v=(1.0,)*n;f=down(M,v,sorted(set(J)|set(K)));c=0
    while max(abs(x-y) for x,y in zip(v,f))>1e-6: v=down(M,v,(J,K)[c%2]);c+=1
    return c
for name,S,T,J in [('F4->E6',F4,E6,[(1,6),(3,5),(4,),(2,)]),('I2(8)->F4',I8,F4,[(1,4),(2,3)]),('H3->D6',H3,D6,[(1,5),(2,4),(3,6)]),('H4->E8',H4,E8,[(8,1),(7,3),(6,4),(5,2)])]:
    ok=all(mu(T,J[a],J[b])==S[a][b] for a in range(len(J)) for b in range(len(J)) if a!=b)
    print(name,ok)
