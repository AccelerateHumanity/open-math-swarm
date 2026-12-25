from math import comb
def lucas(n,k,p=3):
    r=1
    while n or k:
        a,b=n%p,k%p
        if b>a: return 0
        r=r*comb(a,b)%p; n//=p;k//=p
    return r
def cat3(n): return (lucas(2*n,n)-lucas(2*n,n+1))%3
def digits(n):
    d=[]
    while n: d.append(n%3); n//=3
    return d
# test criterion: 3 nmid C_n iff digits of n+1 above the lowest are in {0,1}? 
bad=0
for n in range(1,20000):
    d=digits(n+1)
    crit = all(x<2 for x in d[1:])
    if (cat3(n)!=0)!=crit: bad+=1
print("criterion mismatches",bad)
res={1:[],2:[]}
for k in range(0,3000):
    v=cat3(2**k-1)
    if v: res[v].append(k)
print(res)
