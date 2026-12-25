import sys, itertools, re
def info(D):
    n=len(D[0]);S=set(D);al=sorted(D[0])
    h={}
    for p in D:
        for i in range(n-1):
            q=p[:i]+p[i+1]+p[i]+p[i+2:]
            if q in S and p<q:
                k=''.join(sorted(p[i:i+2]));h[k]=h.get(k,0)+1
    const=[a+b for a,b in itertools.combinations(al,2) if a+b not in h]
    d={x:sum(v for k,v in h.items() if x in k) for x in al}
    full=all(''.join(sorted(p[i:i+2])) in h for p in D for i in range(n-1))
    return n,const,h,d,full
def rm(D,x): return sorted({p.replace(x,'') for p in D})
if __name__=='__main__':
  for f in sys.argv[1:]:
    for l in open(f):
        if re.match(r'^[0-9a-f]{5,} ',l):
            D=l.split()
            n,c,h,d,full=info(D)
            print(n,len(D),'const',c,'d',d,'full',full,'removable',[x for x in D[0] if info(rm(D,x))[4]],'E',sum(h.values()))
