# Direct check from the definition: S = {1..m}, v = id, relations i > i+1 in S for i in BL (1-based); compositions d.
# Order: a<=b iff every decreasingly sorted prefix of a is entrywise >= that of b. Moebius by its recursion on [a,b].
import sys
def le(a,b): return all(x>=y for n in range(1,len(a)+1) for x,y in zip(sorted(a[:n],reverse=True),sorted(b[:n],reverse=True)))
def interval(a,b,BL):
    m=len(a); A=[sorted(a[:n],reverse=True) for n in range(m+1)]; B=[sorted(b[:n],reverse=True) for n in range(m+1)]; out=[]
    def rec(p,left):
        n=len(p)
        if n==m: out.append(tuple(p)); return
        for v in sorted(set(left)):
            if n in BL and p[-1]<v: continue
            q=p+[v]; s=sorted(q,reverse=True)
            if all(x>=y>=z for x,y,z in zip(A[n+1],s,B[n+1])):
                l=list(left); l.remove(v); rec(q,l)
    rec([],list(a)); return out
def mobius(a,b,BL):
    I=interval(a,b,BL); a=tuple(a); b=tuple(b); m=len(a)
    vals=sorted(set(a)); f={z:[sum(x>=c for x in z[:n]) for n in range(1,m) for c in vals[1:]] for z in I}
    I.sort(key=lambda z:-sum(f[z])); assert I[0]==a and I[-1]==b
    mu={}
    for i,z in enumerate(I):
        mu[z]=1 if i==0 else -sum(mu[y] for y in I[:i] if mu[y] and all(p>=q for p,q in zip(f[y],f[z])))
    return mu[b],len(I),sum(1 for x in mu.values() if x)
if __name__=='__main__':
    a0=[3,6,7,0,9,11,1,2,10,4,8,5]; b0=[0,3,6,1,4,9,2,7,11,5,8,10]
    mp={0:0,1:1,2:2,3:2,4:3,5:4,6:4,7:5,8:6,9:6,10:7,11:8}
    a=[mp[x] for x in a0]; b=[mp[x] for x in b0]; BL={3,6,9}
    assert all(a[i-1]>=a[i] and b[i-1]>=b[i] for i in BL) and le(a,b)
    print(a,b,len(interval(a,b,BL)),flush=True); print(mobius(a,b,BL))
