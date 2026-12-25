# Check Yang (arXiv 2312.10909) Conj 5.1, 5.2 thresholds for forward differences Delta^k p, Delta^k pbar
import sys
from math import comb
NMAX=int(sys.argv[1]); which=sys.argv[2]
def partitions(N):
    p=[1]+[0]*N
    for n in range(1,N+1):
        s=0; k=1
        while True:
            g1=k*(3*k-1)//2
            if g1>n: break
            sg=1 if k%2 else -1
            s+=sg*p[n-g1]
            g2=k*(3*k+1)//2
            if g2<=n: s+=sg*p[n-g2]
            k+=1
        p[n]=s
    return p
def overpartitions(N):
    # pbar * theta = 1, theta = 1 + 2 sum_{j>=1} (-1)^j q^{j^2}
    pb=[1]+[0]*N
    for n in range(1,N+1):
        s=0; j=1
        while j*j<=n:
            s+=2*(-1)**j*pb[n-j*j]; j+=1
        pb[n]=-s
    return pb
def fdiff(a,k):
    for _ in range(k): a=[a[i+1]-a[i] for i in range(len(a)-1)]
    return a
def detint(M):
    M=[r[:] for r in M]; n=len(M); prev=1; sign=1
    for i in range(n-1):
        if M[i][i]==0:
            sw=next((r for r in range(i+1,n) if M[r][i]),None)
            if sw is None: return 0
            M[i],M[sw]=M[sw],M[i]; sign=-sign
        for r in range(i+1,n):
            for c in range(i+1,n):
                M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//prev
        prev=M[i][i]
    return sign*M[n-1][n-1]
TL={'p':[[70,301,738,1413,2346,3557,5062,6873,9006,11467,14270],[138,451,986,1767,2816,4151,5786,7733,10006,12613,15566],[234,637,1272,1767,3334,4795,6562,8649,11064,13819,16922],[362,859,1602,2609,2346,5491,7394,9619,12180,15083,18340],[522,1121,1974,3101,4518,6241,8280,10649,13356,16411,19822]],
    'pb':[[7,50,142,294,509,799,1167,1616,2146,2778,3497],[21,89,208,390,641,967,1371,1859,2440,3111,3785],[45,131,277,489,773,1126,1575,2105,2722,3435,4241],[69,179,352,588,908,1300,1779,2345,3001,3753,4601],[98,232,429,698,1045,1473,1985,2587,3282,4073,4963]]}
X=None
TD={'p':[[1,69,345,879,1709,2857,4347,6197,8419,11029,14039],[7,137,503,1145,2091,3369,4995,6987,9359,12123,15293],[X,233,X,1451,X,3929,X,7831,X,13275,X],[67,361,929,1797,2997,4537,6443,8729,11405,14485,17979],[X,521,X,2189,X,5197,X,9683,X,15755,X]],
    'pb':[[1,6,62,185,389,674,1055,1535,2120,2813,3620],[1,20,104,257,494,821,1241,1766,2396,3134,3992],[X,44,X,335,X,965,X,1991,X,3449,X],[10,68,200,416,716,1115,1613,2216,2930,3758,4706],[X,97,X,496,X,1264,X,2440,X,4066,X]]}
TT={'p':[174,284,424,600,810],'pb':[33,57,87,118,173]}
TI={'p':[329,483,675,903,1171],'pb':[64,98,143,194,255]}
base=partitions(NMAX) if which=='p' else overpartitions(NMAX)
for k in range(1,6):
    a=fdiff(base,k); N=len(a)
    for m in range(1,12):
        thr=TL[which][k-1][m-1]
        neg=[n for n in range(0,N-2*m) if sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))<0]
        last=neg[-1] if neg else -1
        flag="OK" if last+1==thr else ("FALSE(counterex n=%d)"%last if last>=thr else "thr not minimal(true min %d)"%(last+1))
        print("%s Lag k=%d m=%d claimed=%d minimal=%d %s"%(which,k,m,thr,last+1,flag),flush=True)
    # Turan order 3 at n: 4(a_n^2-a_{n-1}a_{n+1})(a_{n+1}^2-a_n a_{n+2}) >= (a_n a_{n+1}-a_{n-1}a_{n+2})^2
    bad=[n for n in range(1,N-2) if 4*(a[n]**2-a[n-1]*a[n+1])*(a[n+1]**2-a[n]*a[n+2])-(a[n]*a[n+1]-a[n-1]*a[n+2])**2<0]
    print("%s Turan3 k=%d claimed=%d last_fail=%s"%(which,k,TT[which][k-1],bad[-1] if bad else None),flush=True)
    def I(n):
        a0,a1,a2,a3,a4=a[n:n+5]
        A=a0*a4-4*a1*a3+3*a2*a2; B=-a0*a2*a4+a2**3+a0*a3*a3+a1*a1*a4-2*a1*a2*a3
        return A**3-27*B**2
    bad=[n for n in range(0,N-5) if I(n)<=0]
    print("%s I k=%d claimed=%d last_fail=%s (I(a_n..a_n+4))"%(which,k,TI[which][k-1],bad[-1] if bad else None),flush=True)
    for m in range(1,12):
        thr=TD[which][k-1][m-1]
        if thr is None: continue
        hi=min(N-m, int(thr*1.3)+300)
        lo=max(m, int(thr*0.7)-50)
        bad=[n for n in range(lo,hi) if detint([[a[n-i+j] for j in range(1,m+1)] for i in range(1,m+1)])<=0]
        last=bad[-1] if bad else None
        print("%s Det k=%d m=%d claimed=%d window[%d,%d) last_nonpos=%s %s"%(which,k,m,thr,lo,hi,last,"FALSE" if last is not None and last>=thr else ""),flush=True)
