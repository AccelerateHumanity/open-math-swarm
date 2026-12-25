# Sanity checks (NOT part of the proof) for the finite steps of writeup.md
import itertools, random
# Lemma 2: ball-by-ball search: maps of [-W,W] into Z, phi(0)=0, preserving "y-x in D"; must be +-id near 0
def lemma2(D,W=14,core=4):
    D=set(D)|{-d for d in D}; L=max(D); order=sorted(range(-W,W+1),key=lambda t:(abs(t),t))
    germs=set(); cnt=0
    def rec(i,phi,used):
        nonlocal cnt
        cnt+=1
        if cnt>400000: raise RuntimeError
        if i==len(order):
            germs.add(tuple(phi[t] for t in range(-core,core+1))); return
        x=order[i]; base=x-1 if x>0 else x+1
        for d in D:
            y=phi[base]+d
            if y in used: continue
            if all(((x-t) in D)==((y-phi[t]) in D) for t in phi):
                phi[x]=y; used.add(y); rec(i+1,phi,used); del phi[x]; used.discard(y)
    rec(1,{0:0},{0}); return germs
core=4; good={tuple(range(-core,core+1)),tuple(range(core,-core-1,-1))}
ok=bad=skip=0
for r in range(1,4):
    for D in itertools.combinations(range(1,8),r):
        if 1 not in D: continue
        try: g=lemma2(D)
        except RuntimeError: skip+=1; continue
        if g<=good: ok+=1
        else: bad+=1; print("extra germs (window too small, or lemma false)",D,len(g))
print("lemma2 ok",ok,"extra",bad,"skipped",skip)
# Lemma 5: signed moves generate all positive permutations; all signed ones if eps!=eps'
def flip(b,e): return b if e>0 else [(-x) for x in reversed(b)]
for k in range(2,6):
    for e,f in itertools.product((1,-1),repeat=2):
        start=tuple(range(1,k+1)); seen={start}; st=[start]
        while st:
            c=st.pop()
            for S in range(1<<k):
                a=[c[i] for i in range(k) if S>>i&1]; b=[c[i] for i in range(k) if not S>>i&1]
                n=tuple(flip(a,e)+flip(b,f))
                if n not in seen: seen.add(n); st.append(n)
        assert all(p in seen for p in itertools.permutations(start))
        import math
        assert len(seen)==math.factorial(k)*(1 if e==f==1 else 2 if e==f else 2**k)
print("lemma5 ok")
# Lemma 7: parity statements
def par(seq): return sum(seq[i]>seq[j] for i in range(len(seq)) for j in range(i+1,len(seq)))%2
for p in (2,4,6,8):
    e=[10*i for i in range(1,p+1)]
    T=lambda x,y: par(e+[x,y])==0
    A,B,C=1,1000,15
    assert T(A,B) and T(B,C) and T(C,A)
    for x,y in itertools.permutations([-3,-2,-1,1001,1002,1003],2): assert T(x,y)==(x<y)
print("lemma7 ok")
