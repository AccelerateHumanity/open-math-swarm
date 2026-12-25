# Independent test in the braid monoid: twisted type A_{n-1} (delta = conjugation by w0). Are all good d-th roots
# conjugate in Br?  Explores all positive conjugates a^{-1} x delta(a), a simple, by left normal forms.
import itertools,sys
def run(n):
    W=list(itertools.permutations(range(n))); e=tuple(range(n)); w0=e[::-1]; N=n*(n-1)//2
    mul=lambda a,b:tuple(a[i] for i in b)
    def inv(a):
        r=[0]*n
        for i,x in enumerate(a): r[x]=i
        return tuple(r)
    ln=lambda a:sum(a[i]>a[j] for i in range(n) for j in range(i+1,n))
    S=[tuple(e[:i]+(i+1,i)+e[i+2:]) for i in range(n-1)]
    dl=lambda a:mul(w0,mul(a,w0))
    rd=lambda a:[i for i in range(n-1) if a[i]>a[i+1]]          # right descents
    def ld(a): return rd(inv(a))
    def nf(fs):                                                # left greedy normal form
        fs=[f for f in fs if f!=e]; ch=True
        while ch:
            ch=False
            for k in range(len(fs)-1):
                a,b=fs[k],fs[k+1]
                while True:
                    m=[i for i in ld(b) if i not in rd(a)]
                    if not m: break
                    a,b=mul(a,S[m[0]]),mul(S[m[0]],b); ch=True
                fs[k],fs[k+1]=a,b
            fs=[f for f in fs if f!=e]
        return tuple(fs)
    L={a:ln(a) for a in W}
    for d in range(2,2*N+1):
        if 2*N%d: continue
        good=[]
        for c in W:
            if L[c]*d!=2*N: continue
            fs=[c if i%2==0 else dl(c) for i in range(d)]
            if nf(fs)!=(w0,w0): continue
            p=e; ok=True
            for i in range(d//2):
                p=mul(p,fs[i]); ok&=L[p]==(i+1)*L[c]
            if ok: good.append((c,))
        if not good: continue
        seen={good[0]}; st=[good[0]]
        while st:
            x=st.pop()
            for a in W:
                if a==e: continue
                y=nf(list(x)+[dl(a)])
                q=mul(inv(a),y[0])                              # a <= y iff a <= y[0]
                if L[a]+L[q]!=L[y[0]]: continue
                z=nf([q]+list(y[1:]))
                if z not in seen: seen.add(z); st.append(z)
        print('2A%d'%(n-1),'d',d,'good',len(good),'all conjugate:',all(g in seen for g in good),'positive conjugates',len(seen),flush=True)
for n in map(int,sys.argv[1:]): run(n)
