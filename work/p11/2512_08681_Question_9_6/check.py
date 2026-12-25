# 1. exhaustive: admissible in both orientations with 2<=e<r,c, e<=E (r-1 and c-1 divide e(e-1))
# 2. numeric test of the lemma: (r-1)|c(e-1), (r-1)|e(e-1), 2<=e<r  =>  gcd(c,e) > gcd(r,e)
from math import gcd
import sys
def run(E):
    spf=list(range(E+2))
    for i in range(2,int((E+2)**.5)+1):
        if spf[i]==i:
            for j in range(i*i,E+2,i):
                if spf[j]==j: spf[j]=i
    def fac(n):
        d={}
        while n>1: d[spf[n]]=d.get(spf[n],0)+1; n//=spf[n]
        return d
    pairs=0; both=0; bad=0
    for e in range(2,E+1):
        D=[1]
        for m in (e,e-1):
            for p,a in fac(m).items(): D=[x*p**i for x in D for i in range(a+1)]
        D=[d for d in D if d>=e]
        for A in D:
            r=A+1; h=gcd(r,e)
            for C in D:
                c=C+1
                if c*(e-1)%A==0:
                    pairs+=1
                    if not gcd(c,e)>h: bad+=1; print("LEMMA FAILS",e,r,c)
                    if r*(e-1)%C==0: both+=1; print("BOTH",e,r,c)
    print("E",E,"one-sided pairs",pairs,"lemma failures",bad,"two-sided",both)
run(int(sys.argv[1]))
