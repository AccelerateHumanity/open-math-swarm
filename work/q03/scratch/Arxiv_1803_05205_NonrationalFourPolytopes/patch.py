s=open('search.py').read()
a=s.index("        cls=set(cl)"); b=s.index('        print("chart",sg')
new='''        cls=set(cl)
        K=MID
        import itertools as I
        def rec(rest,mids):
            # enumerate ordered assignments of K interior slots
            if len(mids)==K: yield rest,mids; return
            for c in cl:
                if c and set(c)<=rest:
                    for ties in tieopts(c): yield from rec(rest-set(c),mids+[(c,ties)])
        def tieopts(c):
            # minimal sets of points hitting all the lines of c, size<=TIE
            for r in range(1,TIE+1):
                for T in I.combinations(range(9),r):
                    if all(set(T)&set(inner[j]) for j in c) and all(any(not (set(T)-{p})&set(inner[j]) for j in c) for p in T): yield T
        full=set(range(n))
        for rest,mids in rec(full,[]):
            ext=sum(len(T) for _,T in mids)
            if ext>MAXX: continue
            for s0 in cl:
                if not set(s0)<=rest: continue
                s1=tuple(sorted(rest-set(s0)))
                if s1 not in cls: continue
                if (s0,mids)>(s1,mids[::-1]): continue
                CNT[0]+=1
                for th in THS:
                    r=lp(R,seg,[(s0,())]+mids+[(s1,())],[(0,1)]+th+[(1,0)],n)
                    if r is not None:
                        print("FOUND",11+ext,t,tuple(map(int,sg)),desc(N,seg,s0),[(desc(N,seg,c),[N[p] for p in T]) for c,T in mids],desc(N,seg,s1),th,flush=True)
                        out.append((11+ext,t,tuple(map(int,sg)),s0,mids,s1,th,r));break
        continue
'''
s=s[:a]+new+s[b:]
a=s.index("def lp("); b=s.index('if __name__')
s=s[:a]+'''def lp(R,seg,slots,ths,n,ret=False):
    cop=[[i] for i in range(9)];pts=list(range(9))
    for s,T in slots:
        for p in T: cop[p].append(len(pts));pts.append(p)
    cur=[0]*9;tight=[]
    for s,T in slots:
        tight.append([{cop[i][cur[i]]}|({cop[i][cur[i]+1]} if i in T else set()) for i in range(9)])
        for p in T: cur[p]+=1
    np_=len(pts)
    L=[(j,k) for k,(s,T) in enumerate(slots) for j in s]
    nv=2*np_+3*len(L);Aeq=[];Aub=[]
    for l,(j,k) in enumerate(L):
        on=set().union(*[tight[k][i] for i in seg[j]])
        for m in range(np_):
            row=np.zeros(nv);row[2*m]=ths[k][0];row[2*m+1]=ths[k][1];row[2*np_+3*l:2*np_+3*l+3]=R[pts[m]]
            (Aeq if m in on else Aub).append(row)
    # quick kill: rank argument via LP
    r=linprog(np.zeros(nv),A_ub=-np.array(Aub),b_ub=-np.ones(len(Aub)),A_eq=np.array(Aeq),b_eq=np.zeros(len(Aeq)),bounds=[(None,None)]*nv,method='highs')
    if r.status!=0: return None
    return (pts,L,r.x) 
CNT=[0]
'''+s[b:].replace('''    out=[]
''','''    out=[]
    MID=int(sys.argv[1]);TIE=int(sys.argv[2]);MAXX=int(sys.argv[3])
    if MID==0: THS=[[]]
    if MID==1: THS=[[(1,1)]]
    if MID==2: THS=[[(1,2**k),(2**k,1)] for k in (1,.2,3)]
''').replace("run(t,1,out)","run(t,1,out);print(CNT)").replace("print(len(out))","print(len(out));import pickle;pickle.dump(out,open('out_%s.pkl'%'_'.join(sys.argv[1:]),'wb'))")
open('search2.py','w').write(s)
