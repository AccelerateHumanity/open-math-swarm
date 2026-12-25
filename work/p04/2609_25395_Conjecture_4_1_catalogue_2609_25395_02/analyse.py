# reads inf_search output; prints exact word lengths of t_beta and of the partial products
import sys
g=list(map(int,sys.argv[1].split())); G=[[2]*3 for _ in range(3)]
for (i,j),x in zip([(1,0),(2,0),(2,1)],g): G[i][j]=G[j][i]=-x
dot=lambda a,b:sum(a[i]*G[i][j]*b[j] for i in range(3) for j in range(3))
E=[(1,0,0),(0,1,0),(0,0,1)]
def word(mu): # mu=(<x^-1 rho,e_i>): word of x
    w=[];mu=list(mu)
    while True:
        k=[i for i in range(3) if mu[i]<0]
        if not k: return w[::-1]
        i=k[0]; c=mu[i]; mu=[mu[j]-c*G[i][j] for j in range(3)]; w.append(i)
ref=lambda a,x:(lambda c:tuple(x[i]-c*a[i] for i in range(3)))(dot(a,x))
def step(mu,a):
    c=sum(m*y for m,y in zip(mu,a)); assert c>0; return tuple(mu[j]-c*dot(a,E[j]) for j in range(3))
out=[];cur=None
for l in open(sys.argv[2]):
    p=l.split()
    if p[0]=='beta': cur=(tuple(map(int,p[1:4])),[]); 
    if p[0]=='beta' and 'FOUND' in l: out.append(cur)
    if p[0]=='t:': cur[1].append(tuple(map(int,p[1:4])))
res=[]
for b,A in out:
    mu=(1,1,1);ws=[]
    for a in A: mu=step(mu,a); ws.append(''.join(map(str,word(mu))))
    ip=sorted(dot(A[i],A[j]) for i in range(len(A)) for j in range(i) if A[i]!=A[j])
    res.append((sum(map(len,ws)),b,A,ws,ip))
res.sort()
for r in res[:4]: print(r)
