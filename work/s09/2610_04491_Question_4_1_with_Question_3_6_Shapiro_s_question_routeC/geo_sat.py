"""CEGAR SAT search for inverse-closed X in a syllable ball of an amalgam A *_C B with geodetic Cayley graph.
Usage: geo_sat.py GROUP R K DEPTH [maxsec]
 R = syllable radius of X; K = required bound on X-length of the generators; DEPTH = verified uniqueness radius."""
import sys, time, itertools
from pysat.solvers import Solver

def perm_group(gens):
    n=len(gens[0]); e=tuple(range(n)); els=[e]; seen={e}
    for x in els:
        for g in gens:
            y=tuple(x[g[i]] for i in range(n))      # x*g : i -> x(g(i))
            if y not in seen: seen.add(y); els.append(y)
    return els
def pm(x,y): return tuple(x[i] for i in y)
def pinv(x):
    r=[0]*len(x)
    for i,a in enumerate(x): r[a]=i
    return tuple(r)

class Amalgam:
    """factors as perm groups; Cs = list of paired elements (a_i,b_i) giving the identified subgroup (first=identity)."""
    def __init__(self, Agens,Bgens,pairs):
        self.F=[perm_group(Agens),perm_group(Bgens)]
        self.C=[[p[0] for p in pairs],[p[1] for p in pairs]]
        self.split=[]
        for f in (0,1):
            sp={}
            for x in self.F[f]:
                if x in sp: continue
                rep = self.F[f][0] if x in self.C[f] else x
                for ci,c in enumerate(self.C[f]): sp[pm(rep,c)]=(rep,ci)
            self.split.append(sp)
        self.e=((),0); self.ids={self.e:0}; self.els=[self.e]; self.word=[()]; self.cache={}
    def rmul_nf(self,g,f,y):
        syl,ci=g
        z=pm(self.C[f][ci],y)
        if syl and syl[-1][0]==f:
            z=pm(syl[-1][1],z); syl=syl[:-1]
        rep,c2=self.split[f][z]
        if rep!=self.F[f][0]: syl=syl+((f,rep),)
        return (syl,c2)
    def id(self,g):
        i=self.ids.get(g)
        if i is None:
            i=len(self.els); self.ids[g]=i; self.els.append(g)
        return i
    def mul(self,a,b):
        k=(a,b); r=self.cache.get(k)
        if r is None:
            g=self.els[a]; syl,c=self.els[b]
            for f,x in syl: g=self.rmul_nf(g,f,x)
            g=self.rmul_nf(g,0,self.C[0][c])
            r=self.id(g); self.cache[k]=r
        return r
    def inv(self,a):
        g=self.e; syl,c=self.els[a]
        g=self.rmul_nf(g,0,pinv(self.C[0][c]))
        for f,x in reversed(syl): g=self.rmul_nf(g,f,pinv(x))
        return self.id(g)
    def syl(self,a): return len(self.els[a][0])
    def ball(self,R):
        out=[0]; seen={0}; 
        for x in out:
            for f in (0,1):
                for y in self.F[f]:
                    z=self.id(self.rmul_nf(self.els[x],f,y))
                    if z not in seen and self.syl(z)<=R: seen.add(z); out.append(z)
        return out
    def elt(self,f,x): return self.id(self.rmul_nf(self.e,f,x))

C4=(1,2,3,0); I4=(0,1,2,3)
S3s=(1,0,2); S3t=(0,2,1); I3=(0,1,2)
def group(name):
    if name=='G': return Amalgam([C4],[S3s,S3t],[(I4,I3),(pm(C4,C4),S3s)])
    if name=='DD': return Amalgam([S3s,S3t],[S3s,S3t],[(I3,I3),(S3s,S3s)])
    if name=='C4C4': return Amalgam([C4],[C4],[(I4,I4),(pm(C4,C4),pm(C4,C4))])
    if name=='plain': return Amalgam([S3s,S3t],[(1,0)],[(I3,(0,1))])
    if name=='plain5': return Amalgam([(1,2,3,4,0)],[(1,2,0)],[(tuple(range(5)),I3)])
    raise ValueError(name)

def check(G,X,depth,maxn=400000):
    """returns ('bad',[ (g,[word1,word2]) ...],k) or ('ok',sizes)"""
    X=sorted(X); level={0:0}; par={0:None}; cur=[0]; sizes=[1]
    for k in range(1,depth+1):
        nxt=[]; bad={}
        for h in cur:
            for x in X:
                g=G.mul(h,x)
                l=level.get(g)
                if l is None: level[g]=k; par[g]=(h,x); nxt.append(g)
                elif l==k: bad.setdefault(g,[]).append((h,x))
        def w(h,x):
            o=[x]
            while par[h]: h,y=par[h]; o.append(y)
            return o[::-1]
        if bad: return 'bad',[(g,[w(*par[g])]+[w(*p) for p in ps]) for g,ps in bad.items()],k,level
        sizes.append(len(nxt)); cur=nxt
        if len(level)>maxn: break
    return 'ok',sizes,k,level

def main():
    name,R,K,D=sys.argv[1],*map(int,sys.argv[2:5]); maxs=float(sys.argv[5]) if len(sys.argv)>5 else 800
    G=group(name); B=[g for g in G.ball(R) if g]
    var={}; n=0
    for g in B:
        if g not in var:
            n+=1; var[g]=n; var[G.inv(g)]=n
    S=Solver(name='cadical153'); print(name,'ball',len(B),'vars',n,flush=True)
    top=[n]; L={}; defined=set()
    def Lv(g,j):
        if g==0: return True
        if j<=0 or G.syl(g)>R*j: return False
        if j==1: return var.get(g,False)
        g=min(g,G.inv(g))
        if (g,j) not in L: top[0]+=1; L[(g,j)]=top[0]
        return L[(g,j)]
    def define(g,j):
        g=min(g,G.inv(g))
        if (g,j) in defined: return False
        defined.add((g,j)); v=Lv(g,j); cl=[-v]
        for x in B:
            h=G.mul(G.inv(x),g); u=Lv(h,j-1)
            if u is False: continue
            if u is True: cl.append(var[x]); continue
            top[0]+=1; a=top[0]; S.add_clause([-a,var[x]]); S.add_clause([-a,u]); cl.append(a)
        S.add_clause(cl); return True
    s=G.elt(0,G.C[0][-1]); 
    if len(G.C[0])==2 : S.add_clause([var[s]])
    need=[G.elt(f,x) for f in (0,1) for x in G.F[f] if G.elt(f,x) not in (0,)]
    for g in need: S.add_clause([Lv(g,K)])
    # length-2 uniqueness
    t0=time.time(); it=0
    while True:
        if not S.solve(): print('UNSAT iters',it,'time',round(time.time()-t0,1),'defs',len(defined)); return
        m=set(v for v in S.get_model() if v>0); X=[g for g in B if var[g] in m]
        res=check(G,X,D)
        it+=1; new=False
        level=res[3]; lim=res[2]
        # false L's
        for (g,j),v in list(L.items()):
            if v in m and (g,j) not in defined:
                l=level.get(g)
                if (l is None and j<=lim) or (l is not None and l>j): define(g,j); new=True
                elif l is None and not new: define(g,j); new=True
        if res[0]=='bad':
            for g,ws in res[1][:300]:
                for w1,w2 in itertools.combinations(ws[:4],2):
                    cl=set(-var[x] for x in w1+w2)
                    l=Lv(g,res[2]-1)
                    if l is not False: cl.add(l)
                    S.add_clause(list(cl))
            new=True
        if it%50==0: print(it,'|X|',len(X),'fail level',res[2],'t',round(time.time()-t0),'defs',len(defined),flush=True)
        if not new:
            print('CANDIDATE',len(X),'sizes',res[1])
            for x in X: print('   ',G.els[x])
            return
        if time.time()-t0>maxs: print('TIMEOUT',it,'defs',len(defined),'|X|',len(X),'lvl',res[2]); return
if __name__=='__main__': main()
