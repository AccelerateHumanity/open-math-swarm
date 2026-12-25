from trans import *
import numpy as np
P=2147483647
def rank(M):
    M=[ [int(x)%P for x in r] for r in M]; M=np.array(M,dtype=object)
    r=0
    for c in range(M.shape[1]):
        p=next((i for i in range(r,M.shape[0]) if M[i,c]%P),None)
        if p is None: continue
        M[[r,p]]=M[[p,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        for i in range(M.shape[0]):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%P
        r+=1
        if r==M.shape[0]: break
    return r
F=[w for n in range(0,8) for w in product('MDU',repeat=n)]
def vals(step,states):
    # value functions by backward recursion
    memo={}
    def V(s,w):
        if not w: return int(s=='E')
        if s=='E': return 0
        key=(s,w)
        if key not in memo: memo[key]=sum(V(x,w[1:]) for x in step(s,w[0]))
        return memo[key]
    return V
if __name__=="__main__":
  for name,step in(('A',stepA),('B',stepB)):
      reach={():1}; lev=[{()}]
      for i in range(4): lev.append({x for s in lev[-1] for t in 'MDU' for x in step(s,t)}-{'E'})
      V=vals(step,None)
      byk={}
      for l in lev:
          for s in l: byk.setdefault(len(s),set()).add(s)
      for k in sorted(byk):
          S=sorted(byk[k]); M=[[V(s,w) for w in F[:1093+0]] for s in S]
          # distinct value rows
          d={}
          for s,r in zip(S,M): d.setdefault(tuple(r),[]).append(s)
          print(name,'k-1=',k,'states',len(S),'distinct',len(d),'rank',rank([list(r) for r in d]))
          if k<=3: print(list(d.values()))
  