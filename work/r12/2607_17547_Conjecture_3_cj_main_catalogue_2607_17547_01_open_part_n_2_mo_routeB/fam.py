from solve import *
PAT=(22,6,7,6)
def desc(x,h):  # affine descriptor k*h+o
    k=0 if x<h//2 else 1 if x<3*h//2 else 2
    return (k,x-k*h)
def inst(tab,bulk,h):
    A,B,C,E=PAT;u,v=bulk;n=2*h
    def val(d): return d[0]*h+d[1]
    T=[]
    for r in range(n):
        if r<A: T.append(val(tab[r]))
        elif r<h-B: T.append(r+u)
        elif r<h+C: T.append(val(tab[A+r-(h-B)]))
        elif r<n-E: T.append(r+v)
        else: T.append(val(tab[A+B+C+r-(n-E)]))
    return T
if __name__=="__main__":
    A,B,C,E=PAT; out={}
    for h in (60,61):
        n=2*h; Ts=[];tabs=[]
        combos=[[(u,v) for u in(1,3,-1,2,4) for v in (2,4,0,3,1) if (u-v)%2] for _ in range(3)]
        for miss in range(3):
            av=set(enumerate(Ts[0]))&set(enumerate(Ts[1])) if miss==2 else set()
            for b in combos[miss]:
                if miss==1 and (b[0]==tabs[0][1][0] or b[1]==tabs[0][1][1]): continue
                T=solve(h,miss,av-set(specials(h)),(*PAT,*b),tl=40)
                if isinstance(T,list): break
                print(h,miss,b,T,flush=True)
            assert istrans(h,T); Ts.append(T)
            rows=list(range(A))+list(range(h-B,h+C))+list(range(n-E,n))
            tabs.append(([desc(T[r],h) for r in rows],b)); print(h,miss,tabs[-1],flush=True)
        good=[]
        for g in range(14+h%2-0,240,2):
            ok=g-B>=A
            if ok:
                I=[inst(t,b,g) for t,b in tabs]
                ok=all(istrans(g,x) for x in I) and not set(enumerate(I[0]))&set(enumerate(I[1]))&set(enumerate(I[2]))
            good.append((g,ok))
        print('fails at',[g for g,o in good if not o])
        out[h%2]=tabs
    json.dump(out,open(__file__.replace('fam.py','fam.json'),'w'))
