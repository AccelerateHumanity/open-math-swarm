import ast,sympy as sp
t=sp.symbols('t'); W={}
for f in ('out.txt','out14.txt'):
    for l in open(__file__.rsplit('/',1)[0]+'/'+f):
        if l[0]=='M': continue
        n,r=l.split(' ',1); z,c=ast.literal_eval(r)
        if int(n) not in W or z<W[int(n)][0]: W[int(n)]=(z,c)
W[2]=(1,[1,1])
for n,(z,c) in sorted(W.items()):
    A=[0]*c[0]+[j for j in range(1,len(c)) if c[j]>=1]+[-j for j in range(1,len(c)) if c[j]==2]
    assert len(set(A))==n
    p=sp.Poly(sum(sp.chebyshevt(abs(a),t) for a in A),t)
    # independent: isolate roots of squarefree part in t, count angles
    m1=int(p.eval(-1)==0); q=p.sqf_part()
    iso=[r for r in q.real_roots() if -1<r.evalf(40)<1 and r!=-1] if n>1 else []
    cnt=2*len(iso)+m1
    print(n,z,cnt,sorted(A)); assert cnt==z
