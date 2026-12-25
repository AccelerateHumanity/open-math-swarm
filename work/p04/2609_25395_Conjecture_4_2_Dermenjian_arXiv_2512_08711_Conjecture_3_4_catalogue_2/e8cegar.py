import sys,ctypes,random,time,itertools,json
from pysat.solvers import Solver
lib=ctypes.CDLL('/root/lab/tmp/c42/liborb.so')
buf=(ctypes.c_int*960)(); N=lib.init(buf); R=[tuple(buf[8*k:8*k+8]) for k in range(N)]; ix={r:k for k,r in enumerate(R)}; th=N-1
add=lambda a,b:tuple(x+y for x,y in zip(a,b))
tri=[(ix[a],ix[b],ix[add(a,b)]) for a,b in itertools.combinations(R,2) if add(a,b) in ix]
S=Solver('cadical153'); S.add_clause([-(th+1)])
for a,b,c in tri: S.add_clause([-(a+1),-(b+1),c+1])
limit=float(sys.argv[1]); gs=[]
def build(s):
    no=ctypes.c_int(); ed=ctypes.c_longlong(); g=lib.build((ctypes.c_int*8)(*map(int,s)),ctypes.byref(no),ctypes.byref(ed)); print(s,"nodes",no.value,"edges",ed.value,flush=True); assert g>=0; return g
gs=[build(s) for s in sys.argv[2:]]
cuts=[0]*len(gs); clauses=[]; t0=time.time(); it=0
while time.time()-t0<limit:
    if not S.solve():
        print("UNSAT cuts",cuts,"clauses",len(clauses),"time",time.time()-t0); json.dump(clauses,open('/root/lab/tmp/c42/clauses.json','w')); break
    mod=S.get_model(); A=bytes(1 if mod[k]>0 else 0 for k in range(N))
    for i,g in enumerate(gs):
        if not lib.reach(g,A):
            for _ in range(4):
                b=ctypes.create_string_buffer(A,N); o=[a for a in range(N-1) if not A[a]]; random.shuffle(o)
                assert lib.maximal(g,b,(ctypes.c_int*len(o))(*o),len(o))==0
                M=b.raw; L=[a+1 for a in range(N-1) if not M[a]]; S.add_clause(L); clauses.append((i,L))
            cuts[i]+=1; break
    else:
        print("PASSES","".join(map(str,A)),"cuts",cuts); break
    it+=1
    if it%100==0: print(it,cuts,"avg",sum(len(c[1]) for c in clauses[-200:])/200,round(time.time()-t0),flush=True)
