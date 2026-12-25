"""Mirror of the Lean type generator; writes the certificate list b_certs.lean."""
import sympy as sp, itertools, math
from verify7 import conv  # noqa
def go(s,tau):
    out=[]
    for m,j in enumerate(tau):
        if j[2]==0:
            out.append([(0,j[1],0,s)]+[(i[0],i[1],s if i[2]==0 else i[2],i[3]) for i in tau[:m+1]]+tau[m+1:])
    return out
sw=lambda t:[(i[2],i[3],i[0],i[1]) for i in t]
L=[[(0,1,0,1)]]
for s in range(2,8): L=[c for t in L for c in go(s,t)+[sw(c) for c in go(s,sw(t))]]
G=[t for t in L if len({i[:2] for i in t})==7==len({i[2:] for i in t})]
print(len(L),len(G)); assert len(G)==28
s19=[]
out=[]
for T in G:
    xi=sorted({i[0] for i in T}|{i[1] for i in T}); yi=sorted({i[2] for i in T}|{i[3] for i in T})
    X={s:sp.Symbol('x%d'%s) for s in xi}; Y={s:sp.Symbol('y%d'%s) for s in yi}
    X[0]=Y[0]=sp.Integer(0);X[1]=Y[1]=sp.Integer(1)
    v=[X[s] for s in xi if s>1]+[Y[s] for s in yi if s>1]; assert len(v)==6
    f=[]
    for sol in sp.solve([sp.expand(7*(X[r]-X[l])*(Y[t]-Y[b])-1) for l,r,b,t in T],v,dict=True):
        xs={s:sp.sympify(X[s]).subs(sol) for s in xi}; ys={s:sp.sympify(Y[s]).subs(sol) for s in yi}
        if all(float(xs[r]-xs[l])>0 and float(ys[t]-ys[b])>0 for l,r,b,t in T if (xs[r]-xs[l]).is_real): f.append((xs,ys))
    assert len(f)==1
    xs,ys=f[0]
    cx={s:conv(e) for s,e in xs.items()}; cy={s:conv(e) for s,e in ys.items()}
    d=max(c[0] for c in [*cx.values(),*cy.values()])
    def vec(c):
        r=[]
        for s in range(8):
            _,a,b=c.get(s,(1,0,0)); a*=420;b*=420
            assert a==int(a) and b==int(b); r.append((int(a),int(b)))
        return r
    vx,vy=vec(cx),vec(cy)
    W={i:(vx[i[1]][0]-vx[i[0]][0],vx[i[1]][1]-vx[i[0]][1]) for i in T}
    H={i:(vy[i[3]][0]-vy[i[2]][0],vy[i[3]][1]-vy[i[2]][1]) for i in T}
    lin=lambda *z:(sum(c*p[0] for c,p in z),sum(c*p[1] for c,p in z))
    fin='none'
    if d==19:
        c=[]
        for fl in (0,1):
            A,B=(H,W) if fl else (W,H)
            for i1,i2,i4,i5,i6 in itertools.permutations(T,5):
                if lin((25,A[i5]))==lin((63,B[i5])) and lin((5,A[i1]))==lin((7,B[i4])) and lin((10,B[i2]))==lin((15,B[i4]),(-3,B[i5])) \
                  and lin((5,A[i2]))==lin((21,B[i5]),(-5,A[i1])) and A[i6]==lin((1,A[i1]),(-1,A[i5])) and lin((2,B[i6]))==lin((5,B[i4]),(-7,B[i5])):
                    c.append((fl,i1,i2,i4,i5,i6))
        assert c; c=c[0]
        ix=lambda i:'⟨%d, %d, %d, %d⟩'%i
        fin='some (%s, %s)'%('true' if c[0] else 'false',', '.join(map(ix,c[1:])))
    ix=lambda i:'⟨%d, %d, %d, %d⟩'%i
    pr=lambda v:'['+', '.join('(%d, %d)'%p for p in v)+']'
    out.append('  ⟨[%s],\n    %d, %s,\n    %s,\n    %s⟩'%(', '.join(map(ix,T)),d,pr(vx),pr(vy),fin))
open('b_certs.lean','w').write('/-- The 28 types without two rectangles spanning the same lines, with their equal-area\nrealization in units of `n/420` -/\ndef certs : List Cert := [\n'+',\n'.join(out)+']\n')
