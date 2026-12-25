# Independent finite check of the two examples, straight from the paper's definitions.
# Example 1 (maps N->N, tested on an initial segment)
R=range(20000)
a=lambda n:4*n
s=lambda n:2*n
b=lambda n:n//2 if n%4==0 else 2*n+1
for f in (a,s,b):
    v=[f(n) for n in R]; assert len(set(v))==len(v) and 1 not in v
assert all(b(a(s(n)))==a(n) for n in R) and b(a(1))%4!=0
# Example 2: bicyclic normal form q^i p^j (pq=1), times T
def B(u,v):
    m=min(u[1],v[0]); return (u[0]+v[0]-m,u[1]+v[1]-m)
def T(u,v):
    if u[0]==v[0]: return (u[0],u[1]+v[1])
    return u if u[0]=='y' else v
def m(*l):
    r=l[0]
    for z in l[1:]: r=(B(r[0],z[0]),T(r[1],z[1]))
    return r
E=[((i,j),(c,k)) for i in range(3) for j in range(3) for c in 'xy' for k in (1,2)]
assert all(m(m(u,v),w)==m(u,m(v,w)) for u in E for v in E for w in E)
assert all(m(u,u)!=u for u in E)
x,y=('x',1),('y',1)
A=((1,1),y);C=((0,0),y);g=((1,0),x);h=((0,1),x);S=((1,1),x)
assert m(A,g)==m(g,C) and m(C,h)==m(h,A) and m(h,A,g)==C and m(g,C,h)==A
assert m(S,A)==A==m(S,C)==m(A,S)==m(C,S) and A!=C
print("ok")
