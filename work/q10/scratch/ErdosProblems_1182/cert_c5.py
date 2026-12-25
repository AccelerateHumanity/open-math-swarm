# Independent branch-and-bound certificate that the first-moment exponent for
# class assignments of a random d-regular graph into the complement of C5[2n/5] is negative.
# For any y>0: Psi(u) <= (d-1) sum u ln u + (d/2) ln d + d sum lam_i u_i + S(lam)  (weak duality), convex in u.
import math, itertools, heapq, sys
d=int(sys.argv[1]); cap=float(sys.argv[2]); margin=float(sys.argv[3])
NON=[(i,(i+2)%5) for i in range(5)]   # classes i,i+1 are H-adjacent (forbidden); i,i+2 allowed
def lam_opt(u):
    # stationarity: y_i^2 + sum_{j~i} y_i y_j = d u_i, with y=exp(-1/2-lam)
    y=[math.sqrt(max(d*t,1e-9)/3) for t in u]
    for _ in range(60):
        for i in range(5):
            s=y[(i+2)%5]+y[(i-2)%5]; c=max(d*u[i],1e-6)
            y[i]=(-s+math.sqrt(s*s+4*c))/2
            y[i]=max(y[i],1e-9)
    return y
def bound(y,vs):
    S=sum(t*t for t in y)/2+sum(y[i]*y[j] for i,j in NON)+(d/2)*math.log(d)
    L=[-0.5-math.log(t) for t in y]
    b=-1e9
    for v in vs:
        b=max(b,S+sum(((d-1)*t*math.log(t) if t>0 else 0)+d*l*t for t,l in zip(v,L)))
    return b
def verts(lo,hi):
    out=[]
    for f in range(5):
        o=[i for i in range(5) if i!=f]
        for c in itertools.product((0,1),repeat=4):
            v=[0]*5
            for i,b in zip(o,c): v[i]=hi[i] if b else lo[i]
            r=1-sum(v)
            if lo[f]-1e-12<=r<=hi[f]+1e-12: v[f]=max(r,0); out.append(v)
    return out
st=[((0.,)*5,(cap,)*5)]; n=0; worst=-9
while st:
    lo,hi=st.pop()
    vs=verts(lo,hi)
    if not vs: continue
    c=[sum(v[i] for v in vs)/len(vs) for i in range(5)]
    b=bound(lam_opt(c),vs)
    if b<=-margin: n+=1; worst=max(worst,b); continue
    k=max(range(5),key=lambda i:hi[i]-lo[i])
    if hi[k]-lo[k]<1e-4: print("FAIL near",c,b); sys.exit(1)
    m=(lo[k]+hi[k])/2
    st.append((lo,hi[:k]+(m,)+hi[k+1:])); st.append((lo[:k]+(m,)+lo[k+1:],hi))
print("CERTIFIED d",d,"cap",cap,"margin",margin,"boxes",n,"worst",worst)
