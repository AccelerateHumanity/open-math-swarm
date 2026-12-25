s=open('search2.py').read()
s=s.replace("I.combinations(range(9),r)","I.combinations(HV,r)")
s=s.replace("        # segments with interior / endpoints\n","""        hl=[l for l in lines if l not in inner]
        # hull vertices: extreme points of R
        HV=[]
        for i in range(9):
            o=[j for j in range(9) if j!=i]
            rr=linprog(np.zeros(8),A_eq=np.array([R[j] for j in o]).T,b_eq=R[i],bounds=[(0,None)]*8,method='highs')
            if rr.status!=0: HV.append(i)
        b=np.linalg.svd(w[None])[2][1:]
        xy=R@b.T
""",1)
s=s.replace("for th in THS:","for th in (THS if MID!=2 else [[(1,2.0**k),(2.0**k,1)] for k in KS]):")
s=s.replace("CNT=[0]","CNT=[0];KS=(0.3,1,2,4)")
s=s.replace('print("FOUND",11+ext','print("FOUND",11+ext,"hull","".join(N[i] for i in HV)')
s=s.replace("'out_%s.pkl'","'outh_%s.pkl'")
open('search3.py','w').write(s)
