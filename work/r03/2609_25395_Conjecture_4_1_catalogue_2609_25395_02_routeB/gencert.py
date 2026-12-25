"""Generates certificates for the Lean file: reduced words of prefix products, and braid/cancel moves."""
import sys
sys.setrecursionlimit(100000)
E=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
adj=[[j for j in range(8) if (i,j) in E or (j,i) in E] for i in range(8)]
def act(i,v):
    v=list(v);v[i]=sum(v[j] for j in adj[i])-v[i];return tuple(v)
S=[tuple(int(i==j) for j in range(8)) for i in range(8)]
P=set(S);st=list(S)
while st:
    v=st.pop()
    for i in range(8):
        u=act(i,v)
        if min(u)>=0 and u not in P:P.add(u);st.append(u)
P=sorted(P,key=lambda v:(sum(v),v));assert len(P)==120
L=[tuple(map(int,w)) for w in "11121111 01122111 12232211 12232221 11222211 11122221 11232221 11222221 12233221 22343221 22344321 12343221 12343321 12354321 23465431".split()]
th=(2,3,4,6,5,4,3,2)
def uw(a):
    u=[]
    while a not in S:
        i=next(i for i in range(8) if sum(act(i,a))<sum(a)); u.append(i);a=act(i,a)
    return u,S.index(a)
def actW(w,v):
    for i in reversed(w):v=act(i,v)
    return v
def desc(w,s): return min(actW(w,S[s]))<0
# moves act in place; kinds: 0 cancel, 1 commute, 2 braid at index i
def do(w,mv):
    i,k=mv
    if k==0: assert w[i]==w[i+1]; del w[i:i+2]
    elif k==1: assert w[i]!=w[i+1] and w[i+1] not in adj[w[i]]; w[i],w[i+1]=w[i+1],w[i]
    else: assert w[i]==w[i+2] and w[i+1] in adj[w[i]]; w[i:i+3]=[w[i+1],w[i],w[i+1]]
def toend(w,n,s,mv):
    """w[:n] reduced with right descent s: rewrite so w[n-1]=s"""
    t=w[n-1]
    if t==s:return
    toend(w,n-1,s,mv)
    if s in adj[t]:
        toend(w,n-2,t,mv); m=(n-3,2)     # ... t s t -> s t s
    else: m=(n-2,1)
    do(w,m);mv.append(m)
def mulmoves(w,T):
    w=w+T;mv=[];n=len(w)-len(T)
    for s in T:                        # w[:n] reduced, next letter w[n]=s
        if desc(w[:n],s):
            toend(w,n,s,mv);do(w,(n-1,0));mv.append((n-1,0));n-=1
        else:n+=1
    assert n==len(w);return w,mv
def match(w,target):
    mv=[]
    for n in range(len(w),0,-1): toend(w,n,target[n-1],mv)
    assert w==target;return mv
refw=lambda a:(lambda u,s:u+[s]+u[::-1])(*uw(a))
steps=[];w=[];tot=0
for k,a in enumerate(L):
    w,mv=mulmoves(w,refw(a))
    if k==len(L)-1: mv+=match(w,refw(th))
    steps.append((uw(a),mv,list(w)));tot+=len(mv)
if __name__=="__main__":
    print("lens",[len(s[2]) for s in steps],"moves",tot,file=sys.stderr)
    f=lambda v:"⟨"+",".join(map(str,v))+"⟩"
    print("/-- The 120 positive roots of E₈ in simple-root coordinates. -/\ndef P : List V8 := ["+",\n ".join(", ".join(f(v) for v in P[i:i+5]) for i in range(0,120,5))+"]\n")
    print("/-- The 15 roots of the counterexample. -/\ndef L : List V8 := ["+", ".join(map(f,L))+"]\n")
    print("/-- The highest root. -/\ndef th : V8 := "+f(th)+"\n")
    for name,g in (("U","words `u` with `a = u α_s`"),):
        print("/-- For each root `a` of `L`, a word `u` and a letter `s` with `a = u α_s`. -/\ndef U : List (List ℕ × ℕ) := ["+",\n ".join(f"({s[0][0]}, {s[0][1]})" for s in steps)+"]\n")
    print("/-- The word and letter for the highest root. -/\ndef Uth : List ℕ × ℕ := "+f"({uw(th)[0]}, {uw(th)[1]})\n")
    print("/-- Reduced words of the prefix products. -/\ndef R : List (List ℕ) := [[],\n "+",\n ".join(str(s[2]) for s in steps)+"]\n")
    print("/-- Rewriting certificates. -/\ndef Mv : List (List (ℕ × ℕ)) := ["+",\n ".join("["+",".join(f"({i},{k})" for i,k in s[1])+"]" for s in steps)+"]\n")
