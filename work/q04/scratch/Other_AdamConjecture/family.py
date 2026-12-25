# T(O,k,m): u -> O -> {i_1..i_k}; I={i_1<...<i_m} transitive; every other O-I arc goes I->O; I -> u.
import itertools, math
from fractions import Fraction
def runs(adj,d):
    # R[r] = # ordered sequences of r vertex-disjoint nonempty directed paths in O
    R=[0]*(d+1)
    def rec(last,used,r):
        R[r]+=1
        for x in range(d):
            if used>>x&1: continue
            if adj[last]>>x&1: rec(x,used|1<<x,r)
            rec(x,used|1<<x,r+1)
    for s in range(d): rec(s,1<<s,1)
    return R
def surj(k,j,h=None): # maps [k]->{0..j} hitting h prescribed values (default all of 1..j)
    h=j if h is None else h
    return sum((-1)**i*math.comb(h,i)*(j+1-i)**k for i in range(h+1))
def compare(R,d,k,m):
    # j chains, each starting in an entry i_1..i_k (surj(k,j)); a chain followed by O must contain a non-entry
    A=sum(R[j+1]*surj(k,j)*surj(m-k,j) for j in range(0,min(k,d-1)+1))    # paths O->O incl. trivial = sum N(u,o)
    B=sum(R[j]*surj(k,j)*surj(m-k,j,j-1) for j in range(1,min(k,d)+1))   # paths O->I = sum N(o,u)
    return A,B
def brute(adj,d,k,m):
    n=1+d+m; T=[0]*n
    for o in range(d):
        T[0]|=1<<(1+o)
        for p in range(d):
            if adj[o]>>p&1:T[1+o]|=1<<(1+p)
        for i in range(m):
            if i<k:T[1+o]|=1<<(1+d+i)
            else:T[1+d+i]|=1<<(1+o)
    for i in range(m):
        T[1+d+i]|=1
        for j in range(i+1,m):T[1+d+i]|=1<<(1+d+j)
    return T
def cnt(T,s,t):
    n=len(T)
    def f(x,used):
        if x==t:return 1
        return sum(f(y,used|1<<y) for y in range(n) if T[x]>>y&1 and not used>>y&1)
    return f(s,1<<s)
def circ(d,S): return [sum(1<<((i+s)%d) for s in S) for i in range(d)]
if __name__=="__main__":
    # validation of the formula against brute force
    for d,S,k,m in [(3,[1],2,2),(3,[1],2,4),(3,[1],2,5),(5,[1,2],3,3),(5,[1,2],3,4),(5,[1,2],3,5),(3,[1],2,6)]:
        a=circ(d,S);T=brute(a,d,k,m);A,B=compare(runs(a,d),d,k,m)
        print(d,k,m,(A,B),(sum(cnt(T,0,1+o) for o in range(d)),sum(cnt(T,1+o,0) for o in range(d))),[bin(x).count('1') for x in T])
    for d in (3,5,7):
        for S in itertools.product(*[(s,d-s) for s in range(1,(d+1)//2)]):
            a=circ(d,S);R=runs(a,d);k=(d+1)//2
            first=next((m for m in range(k+d,400) if (lambda x:x[0]>x[1])(compare(R,d,k,m))),None)
            print(d,S,R,"R_{k+1}/R_k=",round(R[k+1]/R[k],4),"first m with failure:",first, [round(A/B,4) for A,B in (compare(R,d,k,m) for m in(k+d,20,30,50,200))])
