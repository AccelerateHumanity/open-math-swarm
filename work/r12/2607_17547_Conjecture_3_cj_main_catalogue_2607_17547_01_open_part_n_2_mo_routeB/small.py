from solve import *
out={}
for h in range(14,40):
    t=time.time(); Ts=[]; av=set()
    for miss in range(3):
        # avoid all entries common to previous ones (after the 2nd), except specials
        if miss==2:
            av=set(enumerate(Ts[0]))&set(enumerate(Ts[1]))
        T=solve(h,miss,av-set(specials(h)),tl=300)
        if not isinstance(T,list): print(h,miss,T,flush=True); break
        assert istrans(h,T); Ts.append(T)
    if len(Ts)==3:
        com=set(enumerate(Ts[0]))&set(enumerate(Ts[1]))&set(enumerate(Ts[2]))
        print(h,'common',com,round(time.time()-t,1),flush=True)
        out[h]=Ts
        json.dump(out,open(__file__.replace('small.py','small.json'),'w'))
