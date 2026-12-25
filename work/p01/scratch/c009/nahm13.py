# check Conjecture 6.1 of arXiv 2609.14940 to degree N
N=400
def inv_poch(base,r,N):
    # coefficients of 1/(q^base;q^base)_r
    a=[0]*(N+1);a[0]=1
    for j in range(1,r+1):
        st=base*j
        for d in range(st,N+1): a[d]+=a[d-st]
    return a
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j]+=x*b[j]
    return c
cache={}
def F(a,b,shift=0):
    tot=[0]*(N+1)
    r=0
    while 2*r*r<=N:
        s=0
        while 2*r*r+13*r*s+26*s*s<=N:
            e=2*r*r+13*r*s+26*s*s+a*r+b*s+shift
            if e<=N:
                key=(r,s)
                if key not in cache: cache[key]=mul(inv_poch(1,r,N),inv_poch(13,s,N))
                c=cache[key]
                for d in range(N+1-e): tot[d+e]+=c[d]
            s+=1
        r+=1
    return tot
def prod(res):
    a=[0]*(N+1);a[0]=1
    for n in range(1,N+1):
        if n%13 in res:
            for d in range(n,N+1): a[d]+=a[d-n]
    return a
add=lambda x,y:[i+j for i,j in zip(x,y)]
print(add(F(0,0),F(2,13,1))==prod({1,5,8,12}))
print(add(F(0,0),F(7,26,6))==prod({2,3,10,11}))
print(add(F(4,13),F(6,26,4))==prod({4,6,7,9}))
