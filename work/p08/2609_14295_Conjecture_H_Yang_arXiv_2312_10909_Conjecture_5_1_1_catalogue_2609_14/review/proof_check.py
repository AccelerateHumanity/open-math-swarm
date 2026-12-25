"""Independent recomputation for the PROOF review.
A: p, pbar by the partition-counting recurrence over part sizes (no Euler product, no pentagonal numbers).
B: re-run of the certificates of the Lean file (same parameters) in Python integers.
C: search n+m<=22000 with pbar from the theta recurrence, p from the pentagonal recurrence."""
import re,sys
from math import comb
src=open(sys.argv[1]).read()
def table(name):
    s=src.split('def '+name+' :')[1].split(':=')[1].split(']]')[0]
    return [[int(x) for x in re.findall(r'\d+',r)] for r in s.split('],')]
T1,T2=table('table1'),table('table2')
assert all(len(T)==5 and all(len(r)==11 for r in T) for T in (T1,T2))
def vals(name):
    return [int(x) for x in re.findall(r'\d+',src.split('def '+name+' :')[1].split('[',1)[1].split(']')[0])]
def diff(a,k):
    for _ in range(k): a=[y-x for x,y in zip(a,a[1:])]
    return a
def twoL(a,m,n): return sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))
M=3913
p=[1]+[0]*(M-1)
for i in range(1,M):
    for n in range(i,M): p[n]+=p[n-i]
q=[1]+[0]*(M-1)
for i in range(1,M):
    for n in range(M-1,i-1,-1): q[n]+=q[n-i]      # one overlined copy or none
    for n in range(i,M): q[n]+=q[n-i]             # non-overlined copies
S={'p':p,'pbar':q}
print('p(0..10)',p[:11],'pbar',q[:11])
cases=[('p',3,4,2162,2174,2174,19,12),('p',4,5,3898,3913,3913,26,12),('pbar',1,9,2151,4342,2171,19,12),
 ('pbar',2,8,1860,3758,1879,18,11),('pbar',2,11,3873,7796,3898,26,12),('pbar',3,6,1129,2290,1145,14,11)]
for f,k,m,n,B,N,J,s in cases:
    v=vals(f'vals_{f}_{k}_{m}')
    assert len(v)==2*m+k+1 and v==S[f][n:n+len(v)] and n+len(v)<=N<=J*(6*J+1) and B>=(1 if f=='p' else 2)*N
    t=twoL(diff(v,k),m,0); assert t%2==0 and t<0
    print(f,k,m,n,'threshold',(T1 if f=='p' else T2)[k-1][m-1],'L =',t//2)
    # certificate
    x=1<<B; Md=x**N
    ps=lambda x:sum(x**(j*(6*j+1))+x**((j+1)*(6*j+5)) for j in range(J))
    ng=lambda x:sum(x**((2*j+1)*(3*j+1))+x**((2*j+1)*(3*j+2)) for j in range(J))
    a,b=ps(x),ng(x); e=(a-b)%Md; d=1
    for _ in range(s): d=d*(Md+2-d*e%Md)%Md
    if f=='p': D=d; ok=(D*a-D*b-1)%Md==0
    else:
        e2=ps(x*x)-ng(x*x); D=e2*d*d%Md; ok=(D*(a-b)**2-e2)%Md==0
    assert ok and (a+b)%2==1 and D==sum(c<<(B*i) for i,c in enumerate(S[f][:N]))
    print('   certificate ok; D is exactly sum a(i) x^i',flush=True)
R=22011+30
P=[1]
for n in range(1,R):
    t=0;j=1
    while j*(3*j-1)//2<=n:
        g=j*(3*j-1)//2; u=P[n-g]+(P[n-g-j] if g+j<=n else 0); t+= u if j&1 else -u; j+=1
    P.append(t)
Q=[1]
for n in range(1,R):
    t=0;j=1
    while j*j<=n: t+= Q[n-j*j] if j&1 else -Q[n-j*j]; j+=1
    Q.append(2*t)
assert P[:M]==p and Q[:M]==q
bw=0
for f,a,T in(('p',P,T1),('pbar',Q,T2)):
    for k in range(1,6):
        a=diff(a,1); row=[]
        for m in range(1,12):
            c=[2*(-1)**(j+m)*comb(2*m,j) for j in range(m)]+[comb(2*m,m)]
            bad=[n for n in range(22000-m+1) if sum(c[j]*a[n+j]*a[n+2*m-j] for j in range(m+1))<0]
            th=T[k-1][m-1]; l=bad[-1]; row.append((m,th,l+1,th-l-1)); bw+= l+k>=th
            late=[n for n in bad if n>=th]
            if late: print('FAIL',f,k,m,'threshold',th,'last',l,'count',len(late),late[:3])
        print(f,k,'printed minus least:',[r[3] for r in row],flush=True)
print('entries failing for backward differences:',bw)
