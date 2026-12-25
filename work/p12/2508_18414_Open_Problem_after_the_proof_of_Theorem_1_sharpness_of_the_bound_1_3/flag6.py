# flag algebra bound for the density of acute triples from a list of 6-vertex 3-graphs (codes, lex triples)
import itertools as I,sys,subprocess,collections,pickle
N=6;T=list(I.combinations(range(N),3));ix={t:i for i,t in enumerate(T)}
def flagid(m,lab,ext,cache={}):
    # canonical (type code, flag code) of the substructure on lab (labelled) + ext (unlabelled)
    best=None
    k=len(lab)
    for p in I.permutations(ext):
        v=tuple(lab)+p
        c=0
        for j,t in enumerate(I.combinations(range(len(v)),3)):
            if m>>ix[tuple(sorted((v[t[0]],v[t[1]],v[t[2]])))]&1:c|=1<<j
        if best is None or c<best:best=c
    return best
def typecode(m,lab):
    c=0
    for j,t in enumerate(I.combinations(range(len(lab)),3)):
        if m>>ix[tuple(sorted((lab[t[0]],lab[t[1]],lab[t[2]])))]&1:c|=1<<j
    return c
def canontype(m,quad):
    return min((typecode(m,p),p) for p in I.permutations(quad))
def build(codes):
    flags=collections.defaultdict(dict); rows=[]
    for m in codes:
        row=collections.Counter()
        for k in (0,2,4):
            e=(N-k)//2
            for S in I.combinations(range(N),k):
                # only labelled copies equal to the canonical representative of the type contribute
                tc=canontype(m,S)[0]
                for lab in I.permutations(S):
                    if typecode(m,lab)!=tc: continue
                    rest=[x for x in range(N) if x not in S]
                    ids={}
                    for E in I.combinations(rest,e):
                        d=flags[(k,tc)];f=flagid(m,lab,E);ids[E]=d.setdefault(f,len(d))
                    for E in ids:
                        F=tuple(x for x in rest if x not in E)
                        a,b=ids[E],ids[F]
                        if a<=b: row[((k,tc),a,b)]+=1
        rows.append(row)
    return flags,rows
if __name__=="__main__":
    codes=sorted(int(l.split()[0]) for l in open(sys.argv[1])); out=sys.argv[2]
    flags,rows=build(codes)
    tl=sorted(flags);bl={t:i+1 for i,t in enumerate(tl)}
    print({t:len(flags[t]) for t in tl})
    # csdp primal: max tr(CX), tr(A_i X)=b_i.  blocks: Q_t psd, slacks s_H>=0, z=zp-zm
    # density(H)+<Q,M(H)>+s_H = z ; minimise z
    nb=len(tl)+2;H=len(codes)
    with open(out,'w') as f:
        f.write(f"{H}\n{nb}\n"+" ".join(str(len(flags[t])) for t in tl)+f" -{H} -2\n")
        f.write(" ".join(str(-bin(m).count('1')) for m in codes)+"\n")
        f.write(f"0 {nb} 1 1 -1\n0 {nb} 2 2 1\n")
        for h,r in enumerate(rows,1):
            for (t,a,b),c in sorted(r.items()): f.write(f"{h} {bl[t]} {a+1} {b+1} {c}\n")
            f.write(f"{h} {nb-1} {h} {h} 1\n{h} {nb} 1 1 -20\n{h} {nb} 2 2 20\n")
    pickle.dump((codes,dict(flags),rows,tl),open(out+'.pkl','wb'))
