from gadget import solve
for m in (3,5):
  for M in (m,m+1,m+2,m+3,m+4,2*m,2*m+2,3*m):
    out=[]
    for R1 in range(1,5*m+2):
      best=0
      for R2 in range(R1,5*m+2):
        if solve(m,[2*M,2*R1,2*R2],tl=20): best=R2
        else: break
      if best: out.append((R1,best))
    print(m,M,out,flush=True)
