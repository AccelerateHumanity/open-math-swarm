"""Independent check of the finite data in solution.lean (own parser and checker, exact integers).
Rows are read as linear forms b + sum_i a_i c(U[i]); hypotheses are 'form >= 0'."""
import re,sys,itertools
src=open(sys.argv[1]).read()
ADJ=lambda x,y:(x^y) in (1,2,4,8,15)
V=range(16); S=[0,1,3,7,15]; U=[x for x in V if x not in S]
assert '[2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]' in src and U==[2,4,5,6,8,9,10,11,12,13,14]
nb=[{y for y in V if ADJ(x,y)} for x in V]
assert all(len(n)==5 for n in nb)
assert all(len(nb[x]&nb[y])==(0 if ADJ(x,y) else 2) for x in V for y in V if x!=y)
# tables
tabs={n:eval(v) for n,v in re.findall(r'def ([rf]\d+) : List \(Fin 16\) := (\[.*?\])',src)}
for n,t in tabs.items():
    assert all(t[t[x]]==x for x in V) and all(ADJ(t[x],t[y])==ADJ(x,y) for x in V for y in V)
    if n[0]=='r': assert {t[x] for x in S}==set(S) and t[4]==int(n[1:]) and {t[x] for x in(4,6,9,12,13)}=={4,6,9,12,13}
    else: print(n,'replaces',set(S)-{t[x] for x in S},'by',{t[x] for x in S}-set(S))
assert len(tabs)==10
# parse trees
defs=dict(re.findall(r'def (T\d+) : Tree := (.*?)(?=\n\ndef )',src,re.S))
tok=re.compile(r'\s*(\.sp|\.cl|\.mt|T\d+|-?\d+|[()\[\],])')
def parse(s):
    t=[];i=0;s=s.strip()
    while i<len(s):
        m=tok.match(s,i); assert m,s[i:i+30]; t.append(m[1]); i=m.end()
    p=0
    def val():
        nonlocal p
        a=t[p];p+=1
        if a=='[':
            r=[]
            while t[p]!=']':
                r.append(val())
                if t[p]==',':p+=1
            p+=1;return r
        if a=='(':
            if t[p] in('.sp','.cl','.mt') or t[p][0]=='T':
                r=tree();assert t[p]==')';p+=1;return r
            r=[val()]
            while t[p]==',':p+=1;r.append(val())
            assert t[p]==')';p+=1
            return tuple(r) if len(r)>1 else r[0]
        return int(a)
    def tree():
        nonlocal p
        a=t[p];p+=1
        if a[0]=='T':return parse(defs[a])
        return (a,)+tuple(val() for _ in range({'.sp':3,'.cl':2,'.mt':4}[a]))
    r=tree();assert p==len(t);return r
Z=[0]*12
def form(pn):
    r=Z[:]
    for i in pn[0]: r[i]+=1
    for i in pn[1]: r[i]-=1
    return r
def unit(z): return [0]+[int(u==z) for u in U]
add=lambda a,b:[x+y for x,y in zip(a,b)]; sub=lambda a,b:[x-y for x,y in zip(a,b)]
def farkas(ctx,t,f,s):
    d,l=f; assert d>0
    r=[d*x for x in t]; r[0]-=s
    for i,k in l:
        assert k>=0 and i<len(ctx); r=[a-k*b for a,b in zip(r,ctx[i])]
    assert min(r)>=0
stat={'.cl':0,'.mt':0}; depth=0; types=set(); maxe=0
def chk(ctx,t):
    global depth,maxe
    depth=max(depth,len(ctx)-5)
    if t[0]=='.sp':
        q=form(t[1]); chk([q]+ctx,t[2]); n=[-x for x in q]; n[0]-=1; chk([n]+ctx,t[3]); return
    stat[t[0]]+=1
    if t[0]=='.cl':
        L=t[1]; assert len(set(L))==len(L) and not any(ADJ(x,y) for x in L for y in L)
        farkas(ctx,[0]+[1 if u in L else -1 for u in U],t[2],0); return
    _,D,lr,lz,fp=t; lr=dict(lr); lz=dict(lz); load={z:Z for z in V}; tot=Z
    for a,b,m,f in D:
        assert a!=b and not ADJ(a,b); farkas(ctx,form(m),f,0)
        load[a]=add(load[a],form(m)); load[b]=add(load[b],form(m)); tot=add(tot,form(m))
        for a2,b2,_,_ in D: assert not(ADJ(a,a2) and ADJ(a,b2) and ADJ(b,a2) and ADJ(b,b2))
    for z in V: farkas(ctx,sub(unit(z),load[z]),lr.get(z,(1,[])),0)
    for a,b,_,_ in D:
        for z in nb[a]&nb[b]: farkas(ctx,sub(load[z],unit(z)),lz.get(z,(1,[])),0)
    farkas(ctx,tot,fp,1); maxe=max(maxe,len(D))
ctx0=[sub(unit(4),unit(6)),sub(unit(4),unit(9)),sub(unit(4),unit(12)),sub(unit(4),unit(13)),sub(unit(6),unit(12))]
assert re.search(r'def tree : Tree := T24',src)
defs.setdefault('T24',None)
if defs['T24'] is None: defs['T24']=re.search(r'def T24 : Tree := (.*?)\n\ndef tree',src,re.S)[1]
chk(ctx0,parse('T24'))
print('tree ok; leaves',stat,'max splits on a branch',depth,'max pair types in a matching',maxe)
# five-cycles and automorphisms
cyc=set()
for a in V:
  for b in nb[a]:
    for c in nb[b]-{a}:
      for d in nb[c]-{a,b}:
        for e in (nb[d]&nb[a])-{b,c}: cyc.add(frozenset((a,b,c,d,e)))
def ext(m):
    k=len(m)
    if k==16: yield tuple(m);return
    for y in V:
        if y not in m and all(ADJ(y,m[i])==ADJ(k,i) for i in range(k)): yield from ext(m+[y])
aut=list(ext([]))
print('5-cycles',len(cyc),'automorphisms',len(aut),'orbit of S',len({frozenset(g[x] for x in S) for g in aut}))
