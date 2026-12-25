# Check of an elementary Mackey proof of Dagar Conj 1.1 (arXiv:2610.15762), all n, over Z/p^l:
# (if) for g not in B an explicit b with b, g^-1 b g in B and chi(b) != chi(g^-1 b g); (only if) g=1+p^(l-1)E_ji intertwines
import random
random.seed(3)
def mul(A,B,q):
    n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n))%q for j in range(n)] for i in range(n)]
def inv(A,q,p):
    n=len(A);M=[A[i][:]+[int(i==j) for j in range(n)] for i in range(n)]
    for c in range(n):
        r=next(r for r in range(c,n) if M[r][c]%p);M[c],M[r]=M[r],M[c]
        t=pow(M[c][c],-1,q);M[c]=[x*t%q for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]:
                f=M[r][c];M[r]=[(x-f*y)%q for x,y in zip(M[r],M[c])]
    return [r[n:] for r in M]
I=lambda n:[[int(i==j) for j in range(n)] for i in range(n)]
up=lambda M:all(M[i][j]==0 for i in range(len(M)) for j in range(i))
def conj(g,b,q,p):return mul(mul(inv(g,q,p),b,q),g,q)
def rb(n,q,p):
    return [[0 if j<i else random.choice([x for x in range(1,min(q,400)) if x%p]) if i==j else random.randrange(q) for j in range(n)] for i in range(n)]
ok=0
for n,p,l in [(2,2,3),(3,3,2),(3,3,4),(4,5,2),(4,5,3),(5,5,3),(5,7,4),(6,7,2)]:
    q=p**l;P=p**(l-1)
    for _ in range(400):
        a=random.sample(range(p),n)   # last-layer parameter: chi_i(1+P x)=zeta_p^(a_i x)
        if random.random()<.4:
            w=random.sample(range(n),n)
            if w==sorted(w):continue
            k=[[ (int(i==j)+p*random.randrange(q))%q for j in range(n)] for i in range(n)]
            wm=[[int(w[i]==j) for j in range(n)] for i in range(n)]
            g=mul(mul(rb(n,q,p),mul(wm,k,q),q),rb(n,q,p),q);h=mul(wm,k,q)
            found=False
            for i in range(n):
                b=I(n);b[i][i]=1+P;c=conj(h,b,q,p)
                assert up(c)
                if sum(a[t]*((c[t][t]-1)//P) for t in range(n))%p!=a[i]%p:found=True
            assert found
        else:
            m=random.randrange(1,l);Y=[[random.randrange(q) if j<i else 0 for j in range(n)] for i in range(n)]
            g=[[(int(i==j)+p**m*Y[i][j])%q for j in range(n)] for i in range(n)]
            c=[(j-i,j,i) for j in range(n) for i in range(j) if Y[j][i]%p]
            if not c:continue
            _,j,i=max(c);b=I(n);b[i][j]=p**(l-1-m);d=conj(g,b,q,p)
            assert up(d) and all((d[t][t]-1)%P==0 for t in range(n))
            assert sum(a[t]*((d[t][t]-1)//P) for t in range(n))%p
        ok+=1
    # only if
    for _ in range(3000):
        i,j=sorted(random.sample(range(n),2));g=I(n);g[j][i]=P
        b=rb(n,q,p);b[j][j]=(b[i][i]+p*random.randrange(q))%q
        for k in range(i+1,j):b[k][j]-=b[k][j]%p;b[i][k]-=b[i][k]%p
        d=conj(g,b,q,p);assert up(d)
        r=[d[t][t]*pow(b[t][t],-1,q)%q for t in range(n)]
        assert all(r[t]==1 for t in range(n) if t not in(i,j)) and (r[i]-1)%P==0 and (r[i]*r[j])%q==1
print('all checks passed',ok)
