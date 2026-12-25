import sys
N=2*10**5
st=[0]*(N+2)
for n in range(2,N+2):
    m=n;c=0
    while m>=n:
        m = m//2 if m%2==0 else 3*m+1; c+=1
    st[n]=c+st[m]
bad={1,2,3,4,6,7,9,11,12,14,17,19,22,27}
from collections import Counter
cnt=Counter(); first={}
for n in range(1,N+1):
    d=st[n+1]-st[n]; cnt[d]+=1
    if d not in first: first[d]=n
print({v:(cnt[v],first[v]) for v in cnt if abs(v) in bad})
print("zero frac",cnt[0]/N)
for v in sorted(cnt):
    if v>0 and cnt[-v]==0: print("pos only",v,cnt[v],first[v])
    if v<0 and cnt[-v]==0: print("neg only",v,cnt[v],first[v])
