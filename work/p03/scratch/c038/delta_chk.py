import sys, bisect
lines=open(sys.argv[1]).read().split()
N=int(lines[0]); hs=[int(x) for x in lines[1:]]
S=set(hs); n=len(hs); found=[]
for j in range(n):
    b=hs[j]; lim=2*b
    k=j+1
    while k<n and hs[k]<=lim:
        if hs[k]-b in S: found.append((hs[k]-b,b,hs[k]))
        k+=1
print(sys.argv[1], 'triples', len(found))
for a,b,c in found:
    # recover divisors: d with N^2/d - d = h => d = (-h + sqrt(h^2+4N^2))/2
    from math import isqrt
    ds=[(isqrt(h*h+4*N*N)-h)//2 for h in (c,b,a)]
    print(ds)
