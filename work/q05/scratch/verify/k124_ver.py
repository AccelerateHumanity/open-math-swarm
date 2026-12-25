# independent check: own collector; consistency; law [x,y]^3=1 via Higman's lemma (all normal-word pairs of total weight<=class)
import json,sys,itertools,random
d=json.load(open(sys.argv[1]));n=d['n'];W=d['wt'];cl=max(W)
assert all(r==3 for r in d['ro'])
word=lambda e:[i for i in range(n) for _ in range(e[i])]
pw=[word(e) for e in d['pow']];cj=[[word(e) for e in r] for r in d['conj']]
# filtration: weights respected by powers and commutators
for j in range(n):
    assert all(W[k]>=W[j]+1 for k in pw[j])      # powers strictly deeper
    for i in range(j):
        assert cj[j][i][0]==j and all(W[k]>=W[i]+W[j] for k in cj[j][i][1:]),(i,j)
central=[all(cj[j][i]==[j] for i in range(j)) and all(cj[k][j]==[k] for k in range(j+1,n)) for j in range(n)]
def collect(e,w):           # e (exponent list) times word w
    e=list(e);st=list(reversed(w))
    while st:
        g=st.pop()
        if central[g]:
            e[g]+=1
            if e[g]==3: e[g]=0; st.extend(reversed(pw[g]))
            continue
        # move g left past the generators above it
        tail=[]
        for k in range(g+1,n):
            if e[k] and not central[k]:
                tail+=cj[k][g]*e[k]; e[k]=0
        st.extend(reversed(tail))
        e[g]+=1
        if e[g]==3:
            e[g]=0; st.extend(reversed(pw[g]))
    return tuple(e)
one=(0,)*n
mul=lambda a,b:collect(a,word(b))
def inv(a):
    r=one;cur=a          # solve a*r=1 from the left
    x=a
    for i in range(n):
        k=(-x[i])%3
        x=collect(x,[i]*k); r=collect(r,[i]*k)
    assert x==one
    return r
g=[tuple(int(i==j) for i in range(n)) for j in range(n)]
# pcp consistency (standard set for finite exponents)
for i in range(n):
    assert collect(collect(one,pw[i]),[i])==collect(collect(one,[i]),pw[i])
    for j in range(i+1,n):
        # j^3*i = j^2*(j*i) ; j*i^3 = (j*i)*i^2
        assert collect(collect(one,pw[j]),[i])==collect(collect(one,[j,j]),[i]+cj[j][i])
        assert collect(collect(one,[j]),pw[i])==collect(collect(one,[i]+cj[j][i]),[i,i])
        for k in range(j+1,n):
            assert collect(collect(one,[k]),[i]+cj[j][i])==collect(collect(one,[j]+cj[k][j]),[i])
print("consistent, order 3^%d class %d"%(n,cl))
com=lambda x,y:mul(inv(mul(y,x)),mul(x,y))
cube=lambda x:mul(mul(x,x),x)
a,b,c3=map(tuple,d['gens']);c=com(a,b);h=mul(inv(c3),mul(c,c3));t=mul(c,h)
print("orders of a,b,g divide 3:",[cube(x)==one for x in (a,b,c3)],"c^3=1:",cube(c)==one,"(cc^g)^3=",cube(t),"^9=1:",cube(cube(t))==one)
e=c3; L=[]
for _ in range(4): e=com(e,c);L.append(e!=one)
print("[g,c],[g,c,c],.. nontrivial:",L)
by={k:[] for k in range(1,cl)}
def rec(i,e,s):
    if i==n:
        if s: by[s].append(tuple(e))
        return
    for k in range(3):
        if s+k*W[i]<=cl-1: rec(i+1,e+[k],s+k*W[i])
rec(0,[],0)
print("normal words by weight",{k:len(v) for k,v in by.items()},flush=True)
cnt=bad=0
for s in by:
    for u in range(1,cl-s+1):
        for x in by[s]:
            for y in by[u]:
                if u<s or (u==s and y<=x): continue    # [y,x]=[x,y]^-1
                cnt+=1
                if cube(com(x,y))!=one: bad+=1
print("Higman pairs",cnt,"violations",bad,flush=True)
random.seed(5);bad=0
for _ in range(20000):
    x=tuple(random.randrange(3) for _ in range(n));y=tuple(random.randrange(3) for _ in range(n))
    bad+=cube(com(x,y))!=one
print("random pairs 20000 violations",bad)
