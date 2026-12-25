import itertools,os
os.makedirs('g',exist_ok=True)
def table(gens):
    e=tuple(range(len(gens[0]))); els=[e]; 
    for x in els:
        for g in gens:
            y=tuple(x[i] for i in g)
            if y not in els: els.append(y)
    ix={x:i for i,x in enumerate(els)}
    return [[ix[tuple(a[i] for i in b)] for b in els] for a in els]
def prod(A,B):
    a,b=len(A),len(B); return [[A[i//b][j//b]*b+B[i%b][j%b] for j in range(a*b)] for i in range(a*b)]
def Z(n): return [[(i+j)%n for j in range(n)] for i in range(n)]
def semi(n,k,m,c=0): # x^n=1,y^m=x^c, y x y^-1 = x^k ; elements x^a y^b
    def mu(p,q):
        a,b=divmod(p,m); d,f=divmod(q,m); s=a+d*pow(k,b,n)
        if b+f>=m: s+=c
        return (s%n)*m+(b+f)%m
    T=[[mu(p,q) for q in range(n*m)] for p in range(n*m)]
    for p,q,r in itertools.product(range(n*m),repeat=3): assert T[T[p][q]][r]==T[p][T[q][r]]
    return T
def semiA(T,phi): # T group, phi involutive automorphism
    n=len(T); return [[(T[p//2][phi[q//2] if p%2 else q//2])*2+(p+q)%2 for q in range(2*n)] for p in range(2*n)]
G={'1':Z(1),'2':Z(2),'3':Z(3),'4':Z(4),'22':prod(Z(2),Z(2)),'6':Z(6),'S3':semi(3,2,2),'8':Z(8),'42':prod(Z(4),Z(2)),'222':prod(prod(Z(2),Z(2)),Z(2)),'D4':semi(4,3,2),'Q8':semi(4,3,2,2)}
G.update({'12':Z(12),'62':prod(Z(6),Z(2)),'D6':semi(6,5,2),'Dic3':semi(6,5,2,3),'A4':table([(1,2,0,3),(1,0,3,2)])})
A=G['42'] # elts a*2+b
G.update({'16':Z(16),'8x2':prod(Z(8),Z(2)),'4x4':prod(Z(4),Z(4)),'4x2x2':prod(A,Z(2)),'2^4':prod(G['222'],Z(2)),'D8':semi(8,7,2),'SD16':semi(8,3,2),'M16':semi(8,5,2),'Q16':semi(8,7,2,4),'D4x2':prod(G['D4'],Z(2)),'Q8x2':prod(G['Q8'],Z(2)),'4s4':semi(4,3,4)})
# automorphisms of C4xC2: (a,b)->(a,b+a) ; (a,b)->(a+2b,b)
G['22s4']=semiA(A,[a*2+(b+a)%2 for a in range(4) for b in range(2)])
G['Pauli']=semiA(A,[((a+2*b)%4)*2+b for a in range(4) for b in range(2)])
sig=set()
for k,T in G.items():
    n=len(T); assert all(sorted(r)==list(range(n)) for r in T) and T[0]==list(range(n))
    for p,q,r in itertools.product(range(n),repeat=3): assert T[T[p][q]][r]==T[p][T[q][r]]
    if n==16:
        o=[]
        for x in range(n):
            y,c=x,1
            while y: y=T[y][x];c+=1
            o.append(c)
        sig.add((tuple(sorted(o)),sum(T[i][j]==T[j][i] for i in range(n) for j in range(n)), len({T[i][i] for i in range(n)})))
    open('g/'+k,'w').write(str(n)+'\n'+'\n'.join(' '.join(map(str,r)) for r in T))
print(len(G),len(sig))
