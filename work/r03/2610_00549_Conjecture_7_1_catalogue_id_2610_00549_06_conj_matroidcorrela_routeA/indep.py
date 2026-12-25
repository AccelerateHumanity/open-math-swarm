# independent check, bitmask GF(2): closures by explicit span
import sys
from itertools import combinations
def chk(vs,e,f):
    s=len(vs)
    def span(A):
        S={0}
        for i in A: S|={x^vs[i] for x in S}
        return S
    st={}
    for m in range(1<<s):
        A=[i for i in range(s) if m>>i&1]; S=span(A)
        if len(S)==1<<len(A): st[m]=(e in S,f in S)
    F=(1<<s)-1; G=[];B=[]
    for m,x in st.items():
        y=st.get(F^m)
        if y is None: continue
        if x==(True,True) and y==(False,False): G.append(m)
        if x==(True,False) and y==(False,True): B.append(m)
    return G,B,st
if __name__=="__main__":
    W="010001 001110 111100 100001 001101 110100 011011 010011 111110 100010 110011 000110".split()
    v=[int(w,2) for w in W]; G,B,st=chk(v[:-2],v[-2],v[-1]); print(len(G),len(B))
    s=10
    from collections import Counter
    print(Counter((bin(m).count('1')) for m in G),Counter((bin(m).count('1')) for m in B))
    # circuits
    def dep(A):
        x=0
        for i in A:x^=v[i]
        return x==0
    circ=[]
    for k in range(1,8):
        for A in combinations(range(12),k):
            if dep(A) and not any(set(c)<=set(A) for c in circ): circ.append(A)
    print(len(circ),Counter(map(len,circ))); print([c for c in circ if len(c)<=4 or 10 in c or 11 in c])
