# relation between c(4m-1) and c(m) modulo 4, 8 by residue class of m
from collections import Counter
c=[int(x) for x in open('/root/lab/tmp/c.txt')]
N=len(c)-1; M=(N+1)//4
print('density of residues mod 8',Counter(x%8 for x in c))
for mod in (2,4,8):
  print(mod,'pairs (c(m),c(4m-1))',sorted(Counter((c[m]%mod,c[4*m-1]%mod) for m in range(1,M)).items()))
for mm in (8,):
  for r in range(mm):
    print(r,sorted(Counter((c[m]%8,c[4*m-1]%8) for m in range(r or mm,M,mm)).items())[:12])
# classes am+b with c = 0 mod 4 / 8
for A in (2,4,8,16,32,64):
  print(A,'mod2',[b for b in range(A) if all(x%2==0 for x in c[b::A])],'mod4',[b for b in range(A) if all(x%4==0 for x in c[b::A])],'mod8',[b for b in range(A) if all(x%8==0 for x in c[b::A])])
