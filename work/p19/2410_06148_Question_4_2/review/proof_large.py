"""Independent checks of Part C. (i) LP over all sign/adjacency patterns: least |s_w| for a critical pair, D=5000 (worst case).
(ii) exact brute force: Q(r) quadratic, hypergeometric mean, value of E[c|f(x)=a], |.|<=Delta N/(N-1).
(iii) hypergeometric facts behind the four-point step on a grid."""
import itertools, random, math
from fractions import Fraction as F
from scipy.optimize import linprog
D=5000; L=(2-1e-4)*D
# vars: K, tu(a,b,d) tv(a,b,d) tw(a,b,d), s=|S_w|
arr={'abd':1,'bad':-1,'adb':0,'dba':0,'dab':0,'bda':0}; ix={'a':0,'b':1,'d':2}
best=9e9; bestn=9e9
for Auv,Auw,Avw in itertools.product((0,1),repeat=3):
  for cab,cad,cbd in itertools.product((1,-1),repeat=3):
    col={frozenset('ab'):cab,frozenset('ad'):cad,frozenset('bd'):cbd}
    for sg in itertools.product((1,-1),repeat=4):
      signs=dict(zip(arr,(1,-1)+sg)); Au=[];bu=[]
      for g,s in signs.items():
        row=[0]*11; row[0]=1
        for z in range(3): row[1+3*z+ix[g[z]]]=1
        e=Auv*col[frozenset(g[0]+g[1])]+Auw*col[frozenset(g[0]+g[2])]+Avw*col[frozenset(g[1]+g[2])]
        Au.append([-s*v for v in row]); bu.append(-L+s*e)
      e=Auw*cad+Avw*cbd
      for s in(1,-1):
        r=[0]*11; r[9]=s; r[10]=-1; Au.append(r); bu.append(-s*e)
      m=[D-Auv-Auw]*3+[D-Auv-Avw]*3+[D-Auw-Avw]*3
      R=linprog([0]*10+[1],A_ub=Au,b_ub=bu,bounds=[(None,None)]+[(-x,x) for x in m]+[(0,None)],method='highs')
      if R.status==0: best=min(best,R.fun)
      else: assert R.status==2,R
print("(i) least |s_w|/Delta over all patterns:",best/D,">= 15/16:",best/D>=15/16)
random.seed(7); cnt=0
for trial in range(12):
  n=8; V=range(n); prs=list(itertools.combinations(V,2)); pr=random.uniform(.25,.75)
  H=[e for e in prs if random.random()<pr]
  red=set(random.sample(prs,14)); c=[[0]*n for _ in V]
  for i,j in prs: c[i][j]=c[j][i]=1 if (i,j) in red else -1
  deg=[sum(v in e for e in H) for v in V]; Dl=max(deg); k=deg[0]
  if k<2: continue
  Nx=[y for y in V if (0,y) in H]
  for a in V:
    pts=[p for p in V if p!=a]; R=sum(c[a][p]==1 for p in pts); N=n-1; S={}
    for q in itertools.permutations(pts):
      f=(a,)+q; r=sum(c[a][f[y]]==1 for y in Nx); v=sum(c[f[i]][f[j]] for i,j in H); t=S.setdefault(r,[0,0]); t[0]+=v;t[1]+=1
    tot=math.factorial(N); Q={r:F(s,m) for r,(s,m) in S.items()}
    for r,(s,m) in S.items(): assert F(m,tot)==F(math.comb(R,r)*math.comb(N-R,k-r),math.comb(N,k))
    rs=sorted(Q)
    for i in range(len(rs)-3): assert Q[rs[i+3]]-3*Q[rs[i+2]]+3*Q[rs[i+1]]-Q[rs[i]]==0; cnt+=1
    E=F(sum(s for s,_ in S.values()),tot); eH=len(H)-k; RB=2*R-N
    assert E==F(RB,N)*(k-F(2*eH,N-1)) and abs(E)<=F(Dl*N,N-1)
print("(ii) ok, third differences checked:",cnt)
# (iii)
ch=0
for D in (5000,5003,7919,20000,10**6):
  for k in {-(-15*D//16),(31*D)//32,D}:
    for N in {-(-19*D//10)-1,2*D,3*D+1,10*D,100*D}:
      for R in {-(-N//6),N//3,N//2,(2*N)//3,5*N//6}:
        M=N-k; mu=F(k*R,N); Var=F(k*R*(N-R)*M,N*N*(N-1)); l=mu.numerator//mu.denominator; th=mu-l; t=math.isqrt(k-1)+1; W=Var+th*th-th
        assert 0<=W<=t*(t+1)
        for z in (l-t,l,l+1,l+1+t): assert D+32<32*z and D+32<32*(k-z) and z<=R and k-z<=N-R
        ch+=1
print("(iii) parameter points ok:",ch)
