"""The smallest counterexample (genus 33) and its family: m=2h+1, h not in D."""
from itertools import combinations
from verify import invariants,bound,isbasis
def family2(D,h):
    m=2*h+1; return {0,m}|{m+d for d in D}|{m+j for j in range(h+1,2*h)}, 2*m
r=invariants(*family2((1,3,5,6),12)); print(r,"bound",bound(r["g"])); assert (r["g"],r["t"],r["leaf"])==(33,16,True)
c=0
for h in range(3,13):
    for k in range(1,h):
        for D in combinations(range(1,h),k):
            if isbasis(D,h):
                r=invariants(*family2(D,h)); c+=1; assert r["leaf"] and r["g"]==3*h-k+1 and r["t"]==2*h-2*k
print("checked",c)
