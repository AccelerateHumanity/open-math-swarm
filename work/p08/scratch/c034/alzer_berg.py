# D(t)=sum d_n t^n/n!, sum d_n x^(n+1) = 1-exp(-sum r_k x^k), r_k = a/(k+1) related
from mpmath import mp, mpf, factorial, findroot
mp.dps=60
def coeffs(a,c,N=260):
    # L-a = -sum r_k x^k ; r_k=(a+c)/k - a/(k+1)
    r=[mpf(0)]+[(a+c)/k-a/(k+1) for k in range(1,N+1)]
    e=[mpf(1)]+[mpf(0)]*N
    for n in range(1,N+1): e[n]=-sum(k*r[k]*e[n-k] for k in range(1,n+1))/n
    d=[-e[n+1] for n in range(N)]      # D^(n)(0)
    return d
def ev(d,t,k=0):
    s=mpf(0);p=mpf(1)
    for n in range(k,len(d)):
        s+=d[n]*p; p*=t/mpf(n-k+1)
    return s
def mn(d):
    g=[mpf(i)/4 for i in range(1,140)]
    v=[(ev(d,t),t) for t in g]; m=min(v)
    nl=sum(1 for i in range(1,len(v)-1) if v[i][0]<v[i-1][0] and v[i][0]<v[i+1][0])
    return m[0],m[1],nl
print("c, A(-c), a+c, t_b approx, #local min, D'(0), D''(0), bound q1/|D'(0)|, D'' there, zeros of D''")
for c in [0,.01,.02,.05,.08,.1,.15,.2,.3,.4,.5,.6]:
    c=mpf(str(c)); lo,hi=2*(1-c),mpf('2.31')
    for _ in range(22):
        m=(lo+hi)/2
        if mn(coeffs(m,c,140))[0]>=0: lo=m
        else: hi=m
    d=coeffs(lo,c); v=mn(d); q=-d[0]/d[1] if d[1]<0 else mpf(0)
    s=[ev(d,mpf(i)/4,2) for i in range(-80,140)]
    z=[(i-80)/4 for i in range(len(s)-1) if s[i]*s[i+1]<0]
    print(*[mp.nstr(x,6) for x in (c,lo,lo+c,v[1])],v[2],*[mp.nstr(x,5) for x in (d[1],d[2],q,ev(d,q,2))],z,flush=True)
# grid over the region 2<=a+c, a<=2.31, c in [0,.4]: is D''(q)<0 (or D'(0)>=0)?
bad=[];mx=-9
for i in range(0,41):
    c=mpf(i)/100
    for j in range(0,33):
        a=2-c+(mpf('2.31')-2+c)*j/32
        d=coeffs(a,c,110)
        if d[1]>=0: continue
        w=min(ev(d,-d[0]/d[1]*f,2) for f in (mpf(1),mpf(3)/4,mpf(1)/2))
        mx=max(mx,w)
        if w>=0: bad.append((float(a),float(c)))
print("max over grid of min D''",mp.nstr(mx,6),"bad",len(bad),bad[:8])
