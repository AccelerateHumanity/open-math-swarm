# Independent sanity check: A_n - kappa n is bounded and d_{tau q + r} is a function of r and
# a window of d around q (the mechanism of the general proof).
import sys
def seq(a,N):
    k=len(a); isA=bytearray(sum(a)*k*N+100*N+1000); A=[0]; x=0
    for n in range(N):
        s=0
        for c in a:
            x+=1
            while isA[x]: x+=1
            s+=c*x
        A.append(s)
        if s<len(isA): isA[s]=1
    return A
for a in [(1,2),(2,1),(1,3),(1,4),(1,5),(4,1),(1,1,5),(2,3)]:
    N=400000; k=len(a); t=sum(a); kap=k*t+1
    A=seq(a,N); d=[A[n]-kap*n for n in range(N+1)]
    res=None
    for W in range(0,8):
        tab={}; ok=True
        for q in range(W+3,(N-t)//t):
            w=tuple(d[q-W:q+W+1]); v=tuple(d[t*q:t*q+t])
            if tab.setdefault(w,v)!=v: ok=False;break
        if ok: res=(W,len(tab)); break
    print(a,"first",A[1:6],"range of d",min(d[1:]),max(d[1:]),"window radius, #windows",res)
