src=open(__file__.replace('genlean','verify')).read().split('# 2-closed, straight')[0]
exec(src)
P=sorted(pos,key=lambda r:(sum(r),tuple(-x for x in r))); assert [P[i] for i in range(8)]==simple
allr=P+[tuple(-x for x in r) for r in P]; idx={r:k for k,r in enumerate(allr)}
tab=[sum(idx[refl(s,r)]<<(8*k) for k,r in enumerate(allr)) for s in simple]
V=sum(r[c]<<(4*(8*k+c)) for k,r in enumerate(P) for c in range(8))
def word(r):  # r = s_{w1}...s_{wm} alpha_i
    w=[]
    while sum(r)>1:
        i=next(i for i in range(8) if ip(simple[i],r)>0); w.append(i); r=refl(simple[i],r)
    return w,simple.index(r)
ws=[word(r) for r in path]; tw=word(theta)
fmt=lambda l:"["+", ".join(map(str,l))+"]"
D=dict(TABS=",\n    ".join(hex(t) for t in tab),VV=hex(V),
 WORDS=",\n    ".join(f"({fmt(w)}, {i})" for w,i in ws),THW=f"({fmt(tw[0])}, {tw[1]})",
 CIX=", ".join(str(idx[r]) for r in path),TH=str(idx[theta]))
t=open(__file__.replace('genlean.py','template.lean')).read()
for k,v in D.items(): t=t.replace("@@"+k+"@@",v)
open(__file__.replace('genlean.py','cand.lean'),'w').write(t)
