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
bad=[]
for c in range(3,9):
  for b in range(2,c):
    for a in range(1,b):
      o,z=run((a,b,c),200)
      f=[h for h in range(201) if z[h]!=o[h][0]-o[h][1]]
      if f: bad.append((a,b,c,f[0]))
print("three-action discrepancies (sanity, expected by the paper):",len(bad),bad[:5])
print("violating Conj 16 hypothesis:",[t for t in bad if t[1]<=2*t[0] or t[2]>=t[0]+t[1]])
