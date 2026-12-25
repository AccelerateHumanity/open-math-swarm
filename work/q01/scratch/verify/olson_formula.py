import re,math
bad=[];N=0
for l in open('summary_2_128.txt'):
    n,g,k,o=map(int,re.match(r'n=(\d+) groups=(\d+) kE=(\d+).*C_n\)=(\d+)',l).groups())
    N+=1
    if n%2==0: s=math.isqrt(2*n-3)
    else: s=max([t for t in range(1,40) if t*(t+1)//2<n]+[t for t in range(4,40) if t*(t+1)//2-2<n])
    if s+1!=o: bad.append((n,o,s+1))
    assert k==math.isqrt(2*n-1)+1
print(N,'orders; mismatches (n, computed, formula):',bad)
# explicit range from Liu k>=185: largest n with ceil(sqrt(2n))<=184
print(max(n for n in range(1,40000) if math.isqrt(2*n-1)+1<=184))
