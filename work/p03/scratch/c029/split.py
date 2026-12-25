# Search for (r-1)-connected K_{1,r}-free split graphs that are not Hamiltonian (CEGAR with two SAT solvers)
import sys,itertools as I,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def ham(p,q,E):
    # E: list of (k,i) edges. find linear forest (q<p) / Ham cycle (q==p) with deg_I=2, deg_K<=2
    S=Cadical153();y={e:j+1 for j,e in enumerate(E)};top=len(E)
    for i in range(q):
        L=[y[e] for e in E if e[1]==i]
        if len(L)<2: return None
        C=CardEnc.equals(L,2,top_id=top,encoding=EncType.seqcounter);top=max(top,C.nv);S.append_formula(C.clauses)
    for k in range(p):
        L=[y[e] for e in E if e[0]==k]
        if len(L)>2:
            C=CardEnc.atmost(L,2,top_id=top,encoding=EncType.seqcounter);top=max(top,C.nv);S.append_formula(C.clauses)
        if q==p:
            if len(L)<2:return None
            C=CardEnc.atleast(L,2,top_id=top,encoding=EncType.seqcounter);top=max(top,C.nv);S.append_formula(C.clauses)
    while S.solve():
        M=set(v for v in S.get_model() if v>0);F=[e for e in E if y[e] in M]
        adj={};[adj.setdefault(('k',k),[]).append(('i',i)) or adj.setdefault(('i',i),[]).append(('k',k)) for k,i in F]
        seen=set();cyc=[]
        for s in adj:
            if s in seen:continue
            comp=[];st=[s];seen.add(s)
            while st:
                x=st.pop();comp.append(x)
                for z in adj[x]:
                    if z not in seen:seen.add(z);st.append(z)
            ce=[e for e in F if ('k',e[0]) in comp]
            if len(ce)==len(comp): cyc.append(ce)
        if q<p and not cyc: return F
        if q==p and len(cyc)==1 and len(cyc[0])==2*q: return F
        for c in cyc: S.add_clause([-y[e] for e in c])
    return None
def search(r,p,q,tl):
    t0=time.time();x={(k,i):k*q+i+1 for k in range(p) for i in range(q)};top=p*q;S=Cadical153()
    for i in range(q):
        C=CardEnc.atleast([x[k,i] for k in range(p)],r-1,top_id=top,encoding=EncType.seqcounter);top=max(top,C.nv);S.append_formula(C.clauses)
    for k in range(p):
        C=CardEnc.atmost([x[k,i] for i in range(q)],r-1,top_id=top,encoding=EncType.seqcounter);top=max(top,C.nv);S.append_formula(C.clauses)
    for k in range(p):
        for R in I.combinations(range(q),r-1):
            for k2 in range(p):
                if k2!=k: S.add_clause([-x[k,i] for i in R]+[x[k2,i] for i in R])
    # double-lex symmetry breaking: rows and columns of the KxI matrix lex-nonincreasing
    def lexge(A,B):
        nonlocal top
        eq=None
        for a,b in zip(A,B):
            pre=[] if eq is None else [-eq]
            S.add_clause(pre+[a,-b])  # if equal so far then a>=b
            top+=1;ne=top  # ne <-> eq and (a==b)
            base=[] if eq is None else [eq]
            S.add_clause([-ne]+base) if eq is not None else None
            S.add_clause([-ne,-a,b]);S.add_clause([-ne,a,-b])
            S.add_clause(([-eq] if eq is not None else [])+[ne,a,b]); S.add_clause(([-eq] if eq is not None else [])+[ne,-a,-b])
            eq=ne
    for k in range(p-1): lexge([x[k,i] for i in range(q)],[x[k+1,i] for i in range(q)])
    for i in range(q-1): lexge([x[k,i] for k in range(p)],[x[k,i+1] for k in range(p)])
    it=0
    while S.solve():
        it+=1
        M=set(v for v in S.get_model() if v>0);E=[e for e in x if x[e] in M]
        F=ham(p,q,E)
        if F is None: return ("COUNTEREXAMPLE",E)
        S.add_clause([-x[e] for e in F])
        if time.time()-t0>tl: return ("timeout",it)
    return ("none",it)
r=int(sys.argv[1]);P=int(sys.argv[2]);tl=float(sys.argv[3])
for p in range(r-1,P+1):
    for q in range(1,p+1):
        if p+q<r: continue
        t=time.time();res=search(r,p,q,tl);print(r,p,q,res[0],res[1] if res[0]!="COUNTEREXAMPLE" else sorted(res[1]),round(time.time()-t,1),flush=True)
        if res[0]=="COUNTEREXAMPLE": sys.exit()
