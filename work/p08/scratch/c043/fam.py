exec(open('dice.py').read().split('print("Q01")')[0])
P=list(primerange(3,110)); ok=[];bad=[]
for q in P:
  for r in P:
    if q==r or q*r>5200: continue
    f=[phpq(2,q),phpq(2,r),phpq(q,r),div(up(phpq(2,q),r),phpq(2,q))]
    B=mul(mul(ph(r),ph(r)),mul(f[2],f[3])); 
    A=mul(mul(mul(ph(2),f[1]),mul(ph(2),f[1])),mul(mul(ph(q),f[0]),mul(ph(q),f[0]))); A=mul(A,mul(f[2],f[3]))
    s=A.min()>=0 and B.min()>=0
    if s!=(r%(2*q)==1): bad.append((q,r,s))
    if s: ok.append((q,r))
print(len(ok),ok[:20],"mismatch with r=1 mod q:",bad)
