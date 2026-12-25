import itertools,sys
def posets(n):
    def rec(i,dn):
        if i==n: yield tuple(dn);return
        for d in range(1<<i):
            if all(not(d>>j&1) or dn[j]&~d==0 for j in range(i)): yield from rec(i+1,dn+[d])
    yield from rec(0,[])
def ins(a,c,dn):
    r=[]
    for v in reversed(a):
        if dn[c]>>v&1: r.append(c); c=v
        else: r.append(v)
    r.append(c); return r[::-1]
def E(w,dn):
    a=[]
    for c in w:a=ins(a,c,dn)
    return a
if __name__=="__main__":
  n=6;k=0
  for dn in posets(n):
    mins=[i for i in range(n) if dn[i]==0]
    for x in range(n):
      for x0,z in itertools.permutations(mins,2):
        if not(dn[x]>>x0&1 and dn[x]>>z&1):continue
        for ab in itertools.permutations([i for i in range(n) if i not in(x,x0,z)]):
          ys=[p for p in range(4) if dn[E(ab[:p]+(z,)+ab[p:]+(x,),dn)[0]]>>x0&1]
          zs=[p for p in range(4) if dn[E(ab[:p]+(x0,)+ab[p:]+(x,),dn)[0]]>>z&1]
          if ys and zs:
            k+=1
            if k<12: print([[j for j in range(n) if d>>j&1] for d in dn],'x',x,'x0',x0,'z',z,'rest',ab,'z pos',ys,'x0 pos',zs)
  print(k)
