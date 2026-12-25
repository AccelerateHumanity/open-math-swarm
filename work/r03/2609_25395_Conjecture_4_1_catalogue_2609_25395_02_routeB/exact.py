# exact integers. simply-laced-type form: 2B = [[2,-1,-1],[-1,2,-2],[-1,-2,2]] i.e. W=(3,3,oo): m12=m13=3,m23=oo
import itertools,sys
from fractions import Fraction as F
M=((2,-1,-1),(-1,2,-2),(-1,-2,2))
def ip(a,b): return sum(a[i]*M[i][j]*b[j] for i in range(3) for j in range(3))   # =2B, <a,b^v>=ip
def refl(a,v): c=ip(a,v); return tuple(x-c*y for x,y in zip(v,a))
S=[(1,0,0),(0,1,0),(0,0,1)]
def roots(H):
    R=set(S);st=list(S)
    while st:
        v=st.pop()
        for s in S:
            u=refl(s,v)
            if min(u)>=0 and sum(u)<=H and u not in R:R.add(u);st.append(u)
    return R
def depth(a):
    d=1
    while a not in S:
        for s in S:
            if ip(s,a)>0: a=refl(s,a);d+=1;break
    return d
def cone(a,b,R):
    """roots strictly inside cone(a,b), assuming ip(a,b)>=-1 (then finite: x,y<=1). Raises otherwise"""
    g=ip(a,b)
    if g<=-2: return None
    if g==-1: return {tuple(x+y for x,y in zip(a,b))}
    out=set()
    m=[x+y for x,y in zip(a,b)]
    cr=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    k=max(range(3),key=lambda i:abs(cr[i]));i,j=[(1,2),(2,0),(0,1)][k];D=cr[k]
    for c in R:
        if any(c[t]>m[t] for t in range(3)) or c==a or c==b: continue
        if sum(cr[t]*c[t] for t in range(3)): continue
        x=F(c[i]*b[j]-c[j]*b[i],D);y=F(a[i]*c[j]-a[j]*c[i],D)
        if x>0 and y>0:out.add(c)
    return out
def closure(A,R,cap=40):
    A=set(A);ch=list(A);q=0
    while q<len(ch):
        for b in ch[:q]:
            c=cone(ch[q],b,R)
            if c is None: return None
            for z in c:
                if z not in A:A.add(z);ch.append(z)
        q+=1
        if len(ch)>cap:return None
    return A
if __name__=="__main__":
    H=int(sys.argv[1]);R=roots(4*H);big=roots(4*H)
    def wmul(p,a): # orbit point as functional on simple roots d=(<p,alpha_i>)
        c=sum(x*y for x,y in zip(p,a)); return tuple(p[i]-c*ip(S[i],a) for i in range(3)),c
    res=[]
    for be in sorted((r for r in R if sum(r)<=H),key=lambda r:(depth(r),r)):
        rho=(1,1,1);tg,cb=wmul(rho,be);bound=tuple(cb*x for x in be)
        U=[a for a in R]
        # graph
        nodes={(0,0,0):rho};st=[(0,0,0)];E={}
        while st:
            o=st.pop();E[o]=[]
            for a in U:
                c=sum(x*y for x,y in zip(nodes[o],a))
                if c<=0:continue
                o2=tuple(o[i]+c*a[i] for i in range(3))
                if any(o2[i]>bound[i] for i in range(3)):continue
                if o2 not in nodes:nodes[o2]=wmul(nodes[o],a)[0];st.append(o2)
                E[o].append((a,o2))
        RE={}
        for o in E:
            for a,o2 in E[o]:RE.setdefault(o2,[]).append((a,o))
        # paths of length 5: forward 3, backward 2
        back={}
        for a5,o4 in RE[bound]:
            for a4,o3 in RE.get(o4,[]): back.setdefault(o3,[]).append((a4,a5))
        best=[]
        cache={}
        for a1,o1 in E[(0,0,0)]:
            if a1==be: continue
            for a2,o2 in E[o1]:
                if a2==be: continue
                for a3,o3 in E[o2]:
                    if a3==be: continue
                    for a4,a5 in back.get(o3,[]):
                        if be in(a4,a5):continue
                        L=frozenset((a1,a2,a3,a4,a5))
                        if L not in cache:
                            C=closure(L,big);cache[L]=C
                        C=cache[L]
                        if C is not None and be not in C: best.append((len(C),sum(map(sum,C)),(a1,a2,a3,a4,a5),sorted(C)))
        best.sort()
        print(be,"depth",depth(be),"len",2*depth(be)-1,"nodes",len(nodes),"cex",len(best),best[:3],flush=True)
