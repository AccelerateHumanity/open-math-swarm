"""No spider S(1,a,b,c) with 2<=a<=b<=c and fewer than 46 vertices is CPET: for each one a missing type is found,
with the direct leg-cutting search of verify46.py (independent of spider_filter.cpp)."""
import verify46 as v
def types(n):
    for y in range(2,n+1):
        for x in range(1,y):
            for q in range(1,n//y+1):
                r=n-q*y
                if r%x==0: yield (y,)*q+(x,)*(r//x)
tot=0;surv=[]
for n in range(8,46):
    T=sorted(set(types(n)),key=len,reverse=True); recent=[]
    for a in range(2,n):
        for b in range(a,n):
            c=n-2-a-b
            if c<b: break
            v.LEGS=(1,a,b,c); tot+=1
            for t in recent+T:
                if not v.direct(t):
                    if t in recent: recent.remove(t)
                    recent.insert(0,t); break
            else: surv.append((n,a,b,c))
print("spiders tested:",tot,"without a missing two-size type:",surv)
