# Independent recheck of the counterexample (reviewer part PROOF). Written from the Lean definitions.
import sys
sys.setrecursionlimit(10000)
def pos(t,r):                      # transcription of Swarm.Pos (r=True: reflected copy); Python % = Lean % for modulus 9
    if not r: return (t<0 and t%9 in(0,3)) or t in(0,2) or (t>=12 and t%9 in(3,6))
    return (t<0 and t%9==2) or t in(4,6) or (t>=12 and t%9==5)
cp=lambda t,r:frozenset((t,t+4,t+5) if r else (t,t+1,t+5))
N=400
copies=[cp(t,r) for t in range(-N-9,N+9) for r in(False,True) if pos(t,r)]
cov={}
for c in copies:
    for x in c: cov.setdefault(x,[]).append(c)
assert all(len(cov[x])==1 for x in range(-N,N+1)); print("1. T0 covers each point of [-400,400] exactly once")
# agreement with the block description
bl=[]
A=lambda t:cp(t,False)
R=lambda t:cp(t,True)
for i in range(-60,0): bl+=[A(9*i),R(9*i+2),A(9*i+3)]
bl+=[A(0),A(2),R(4),R(6)]
for i in range(60): bl+=[A(12+9*i),R(14+9*i),A(15+9*i)]
S=set(copies)
assert all(b in S for b in bl if min(b)>-N and max(b)<N)
assert {b for b in bl if min(b)>-N and max(b)<N}=={c for c in S if min(c)>-N and max(c)<N}
print("2. Pos equals the block description")
C={x:cov[x][0] for x in range(-N,N+1)}
for y in range(-N+10,-9):
    if y%9==2: assert C[y]=={y,y+4,y+5}
for z in range(12,N-9):
    if z%9==6: assert C[z]=={z,z+1,z+5}
print("3. the two copies used in the contradiction are right")
# mixed closure: X closed for left pattern, X+s closed for right pattern (s mod 9): component sizes
L=lambda x:{y-x for y in C[-198+x%9]} and {x+(y-(-198+x%9)) for y in C[-198+x%9]}
Rr=lambda x:{x+(y-(198+x%9)) for y in C[198+x%9]}
for s in range(9):
    out=[]
    for x0 in range(9):
        seen={x0};st=[x0]
        while st and len(seen)<500:
            x=st.pop()
            for y in L(x)|{z-s for z in Rr(x+s)}:
                if y not in seen: seen.add(y);st.append(y)
        out.append(len(seen) if len(seen)<500 else 'inf')
    print("4. shift s =",s,"mod 9: common-component sizes",out)
# brute force: all A' with min 0, max<=D: can admissible translates tile the window [-W,W] (overhang free)?
def closed_masks(Apr,Cmap,lo,hi):
    return {b for b in range(lo,hi) if all(Cmap[a+b]<=frozenset(q+b for q in Apr) for a in Apr)}
def tiles(Apr,Cmap,W):
    D=max(Apr); ok=closed_masks(Apr,Cmap,-W-D-1,W+2)
    dead=set()
    # state: frontier f, occupied offsets beyond f
    start=(-W,frozenset())
    st=[start];seen={start}
    while st:
        f,o=st.pop()
        if f>W: return True
        for a in Apr:
            b=f-a
            if b not in ok: continue
            pts={q+b for q in Apr if q+b>=f}
            if pts&o: continue
            n=set(o)|pts
            # points before f lie either outside the window or are already covered by another translate
            if any(-W<=q+b<f for q in Apr): continue
            g=f
            while g in n: n.discard(g); g+=1
            s=(g,frozenset(n))
            if s not in seen: seen.add(s); st.append(s)
    return False
Cper={}
for i in range(-60,60):
    for c in(A(9*i),R(9*i+2),A(9*i+3)):
        for x in c: Cper[x]=c
DM=int(sys.argv[1]); W=int(sys.argv[2]); good=[];goodper=0
for m in range(1<<DM):
    Apr=[0]+[i+1 for i in range(DM) if m>>i&1]
    if len(Apr)%3: continue
    if tiles(Apr,C,W): good.append(Apr)
    if tiles(Apr,Cper,W): goodper+=1
print(f"5. A' in [0,{DM}] tiling [-{W},{W}] by unions of copies: counterexample {len(good)} {good[:5]}; control (purely 9-periodic tiling) {goodper}")
