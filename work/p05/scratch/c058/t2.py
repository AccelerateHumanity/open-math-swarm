import itertools
# Fibonomial sufficiency / necessity
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q): r[i+j]+=x*y
    return r
def uni(c):
    d=[c[i+1]-c[i] for i in range(len(c)//2)]
    return all(x>=0 for x in d[: (len(c)-1)//2 ])
for r in range(2,8):
  suf=[];nec=[]
  for k in range(1,5):
    top={1:30,2:22,3:14,4:9}[k]
    for a in itertools.combinations_with_replacement(range(1,top+1),k):
        P=[1]
        for x in a: P=mul(P,[1]*x)
        s=1+sum(x//r for x in a); div=any(x%r==0 for x in a)
        for b in range(1,s+4):
            B=[0]*(r*(b-1)+1)
            for i in range(b): B[r*i]=1
            u=uni(mul(P,B))
            cond=div or b<=s
            if cond and not u: suf.append((a,b))
            if not cond and u: nec.append((a,b))
  print(r,'suff fails',suf[:5],len(suf),'nec fails',nec[:8],len(nec), {k:sum(len(x[0])==k for x in nec) for k in range(1,5)},flush=True)
