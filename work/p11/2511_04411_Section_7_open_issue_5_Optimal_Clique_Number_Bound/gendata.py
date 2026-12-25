import itertools, json
from clique import mul,gen,cyc,subs
import words as W7
def bfs(gs,n):
    I=tuple(range(n));d={I:()};fr=[I]
    while fr:
        nf=[]
        for x in fr:
            for a,g in enumerate(gs):
                y=mul(x,g)
                if y not in d:d[y]=d[x]+(a,);nf.append(y)
        fr=nf
    return d
fmt=lambda w:'['+','.join(map(str,w))+']'
def L(ws,per=8):
    s=[fmt(w) for w in ws]
    return '[' + ',\n  '.join(', '.join(s[i:i+per]) for i in range(0,len(s),per))+']'
def twogen(H,n,d):
    els=sorted(H,key=lambda h:len(d[h]))
    for x in els:
        for y in els:
            if gen([x,y],n)==H: return x,y
def pick(cands,G,k_need):
    pass
def data(nm,gs,n,classes):
    G=gen(gs,n);d=bfs(gs,n)
    S=[]
    for lst in classes:S+=lst
    assert len(S)==16
    x=[twogen(H,n,d) for H in S]
    out=[f'def {nm}X : List (List ℕ × List ℕ) := '+'['+',\n  '.join('('+fmt(d[a])+', '+fmt(d[b])+')' for a,b in x)+']']
    p0=[];p1=[]
    for i in range(16):
        for j in range(i):
            assert len(S[i])*len(S[j])<len(G)
            e=bfs(list(x[i])+list(x[j]),n); assert len(e)==len(G)
            p0.append(e[gs[0]]);p1.append(e[gs[1]])
    out.append(f'def {nm}P0 : List (List ℕ) := '+L(p0)); out.append(f'def {nm}P1 : List (List ℕ) := '+L(p1))
    print(nm,[len(H) for H in S],max(map(len,p0+p1)))
    return '\n'.join(out)
def adj(H,K,G,n): return len(gen(list(H)+list(K),n))==len(G)
def clique(cl,G,n,need,cur=[]):
    # greedy backtracking picking `need` pairwise adjacent
    def rec(i,ch):
        if len(ch)==need:return ch
        for j in range(i,len(cl)):
            if all(adj(cl[j],K,G,n) for K in ch):
                r=rec(j+1,ch+[cl[j]])
                if r:return r
    return rec(0,cur)
key=lambda H:sorted(H)
out=[]
b=cyc(5,(0,1,2,3,4))
for nm,a,o1,o2 in(('A5',cyc(5,(0,1,2)),4,6),('S5',cyc(5,(0,1)),8,6)):
    G=gen([a,b],5);A=sorted(subs(G,5),key=key)
    Z5=[gen([b],5)]
    V=[]
    for p in range(5):
        V.append([H for H in A if len(H)==o1 and all(h[p]==p for h in H) and len({h[(p+1)%5] for h in H})==4 and (nm=='S5' or all(mul(h,h)==tuple(range(5)) for h in H))][0])
    if nm=='A5': T=[H for H in A if len(H)==6]
    else: T=[H for H in A if len(H)==6 and any(gen([h],5)==H for h in H)]
    assert len(T)==10
    out.append(data(nm,[a,b],5,[V,T,Z5]))
    d=bfs([a,b],5); out.append(f'def {nm}W : List (List ℕ) := '+L(d.values()))
c,s=W7.c,W7.s;G=gen([c,s],7);A=sorted(subs(G,7),key=key)
Z=[H for H in A if len(H)==7];A4=[H for H in A if len(H)==12]
p=[H for H in A4 if any(all(h[q]==q for h in H) for q in range(7))]; l=[H for H in A4 if H not in p]
out.append(data('L7',[c,s],7,[Z,p,l[:1]]))
d=bfs([c,s],7);T24=[d[x] for x in d if x[0]==0]
tg=[t for t in W7.T if t not in W7.mult]
goal=lambda x:W7.o5(x) or x==s or x==W7.s2
r=W7.cover(tg,lambda t:(c,t),goal,2,8)[0]
left=[t for t in tg if not any(goal(W7.ev(w,(c,t))) for w in r)]
for t in left:
    if any(goal(W7.ev(w,(c,t))) for w in r): continue
    e=bfs([c,t],7); r.append(min((e[x] for x in e if goal(x)),key=len))
assert all(any(goal(W7.ev(w,(c,t))) for w in r) for t in tg)
out.append('def chk1W : List (List ℕ) := '+L(r)); out.append('def T24 : List (List ℕ) := '+L(T24))
inv=W7.inv
r=W7.cover([t for t in W7.T if t not in G],lambda t:(c,s,mul(t,mul(c,inv(t))),mul(t,mul(s,inv(t)))),W7.o5,4,5)[0]
out.append('def chk2W : List (List ℕ) := '+L(r))
open('data.txt','w').write('\n'.join(out)+'\n')
