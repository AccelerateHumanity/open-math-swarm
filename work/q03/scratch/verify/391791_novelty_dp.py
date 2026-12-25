# independent: Finset form U and opening scores, small n
from functools import lru_cache
import sys
for n in range(1,15):
    @lru_cache(None)
    def W(m,d):
        if m==0: return d
        a=b=0;t=m
        while t:
            l=t&-t;c=l.bit_length();t^=l
            a=max(a,W(m^l,d+c));b=max(b,W(m^l,abs(d-c)))
        return a+b
    S=n*(n+1)//2;F=2**n-1
    s=[(2**(n-1)*S+W(F^(1<<(c-1)),c))//2 for c in range(1,n+1)]
    print(n,max(s),[i+1 for i,v in enumerate(s) if v==max(s)],(n+3)//2,flush=True)
