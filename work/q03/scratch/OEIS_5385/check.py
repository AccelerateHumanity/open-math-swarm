import numpy as np
N=10**8
s=np.ones(N+1,bool);s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
safe=[p for p in np.nonzero(s)[0] if p>2 and s[(p-1)//2]]
safe=np.array(safe)
# need for every n in [24, N/2]: next safe prime after n < 2n. Check consecutive gaps: q_{k+1} < 2 q_k suffices for n in [q_k, q_{k+1}) ; worst n = q_k
bad=[(a,b) for a,b in zip(safe[:-1],safe[1:]) if a>=23 and b>=2*a]
print(len(safe), bad[:10], max(b/a for a,b in zip(safe[:-1],safe[1:]) if a>=47))
