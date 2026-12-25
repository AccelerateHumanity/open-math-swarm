# Independent implementation of Definition 2 (AvA) and the Section 5 recursion, written from the paper's text.
import sys
def run(S,H):
    o=[];z=[]
    for h in range(H+1):
        L=[(s+o[h-s][1],-o[h-s][0]) for s in S if s<=h]
        o.append((0,0) if not L else (max(L)[0],-max(L)[1]))
        z.append(max([s-z[h-s] for s in S if s<=h],default=0))
    return o,z
n=0
for b in range(1,41):
    for a in range(1,b+1):
        H=12*b
        o,z=run((a,b),H)
        for h in range(H+1):
            n+=1
            if z[h]!=o[h][0]-o[h][1]: print("FAIL",a,b,h);sys.exit()
print("two-action (a<=b<=40, incl. a=b, h<=12b) all agree:",n)
# Control: Section 5 says three-action games do show discrepancies (Figure 3).
bad=[];cnt=0
for c in range(3,29):
  for b in range(2,c):
    for a in range(1,b):
      cnt+=1
      H=12*c
      o,z=run((a,b,c),H)
      f=next((h for h in range(H+1) if z[h]!=o[h][0]-o[h][1]),None)
      if f is not None: bad.append((a,b,c,f,z[f],o[f]))
print("three-action sets with max<=28, h<=12*max:",cnt,"with a discrepancy:",len(bad),bad[:8])
print("of these, inside the hypothesis of Conjecture 16:",[t for t in bad if t[1]<=2*t[0] or t[2]>=t[0]+t[1]][:5])
# Table 1 of the paper: S={3,5}, AvA outcomes
print("S={3,5} AvA outcomes h=0..20:",run((3,5),20)[0])
