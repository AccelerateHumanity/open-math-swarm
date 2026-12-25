# Independent check: literal transcription of Definition 2 (top-down, memoised).
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
DUAL={'FvF':'FvF','FvA':'AvF','AvF':'FvA','AvA':'AvA'}
def table(S):
    @lru_cache(None)
    def o(X,h):
        Sh=[s for s in S if s<=h]
        if not Sh: return (0,0)
        D=DUAL[X]; m=max(o(D,h-s)[1]+s for s in Sh)
        ind=[o(D,h-s)[0] for s in Sh if o(D,h-s)[1]+s==m]
        return (m, min(ind) if X[0]=='A' else max(ind))
    return o
if __name__=='__main__':
    S=tuple(map(int,sys.argv[1].split(','))); h=int(sys.argv[2]); o=table(S)
    for n in range(h+1):
        for X in ('AvF','FvA'):
            for i in (0,1):
                if o('AvA',n)[i]>o(X,n)[i]: print('violation h=%d %s=%s AvA=%s player %d'%(n,X,o(X,n),o('AvA',n),i+1))
    print({X:o(X,h) for X in DUAL})
