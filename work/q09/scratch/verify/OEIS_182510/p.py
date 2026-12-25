a=[0,1]
for n in range(2,3*2**20+10): a.append((a[-1]^n)-a[-2])
print(a[:60]); print([i for i,x in enumerate(a) if x==0])
def least(k):
    M=1<<k; L=3*M; s=[x%M for x in a[:3*L]] 
    assert s[L:]==s[:-L]      # L is a period on 3 blocks
    # least period of purely periodic seq divides L
    for q in (2,3):
        P=L//q
        if s[P:P+L]==s[:L]: return P
    return L
for k in range(1,18): assert least(k)==3*2**k,k
# v recurrence and lifting corollary
for k in range(1,15):
    T=3*2**k; v=[((a[n+T]-a[n])>>k)&1 for n in range(4*T)]
    assert all((a[n+T]-a[n])%2**k==0 for n in range(4*T))
    assert all(v[n]==(v[n-1]+v[n-2]+1)%2 for n in range(2,4*T)); assert any(v[:3]); print(k,v[:3])
print("n=10^3..10^6",[a[10**i] for i in range(3,7)])
