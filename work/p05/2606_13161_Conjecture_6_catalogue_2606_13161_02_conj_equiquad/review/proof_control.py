# Unpruned control: every fixed-point-free involution on 4N darts, N<=3; also shows the face hypothesis matters.
def inv(fr):
    if not fr: yield {}; return
    i=fr[0]
    for j in fr[1:]:
        for m in inv([k for k in fr if k not in(i,j)]): yield {**m,i:j,j:i}
def cyc(f):
    seen=set();L=[]
    for i in f:
        if i in seen: continue
        l=0
        while i not in seen: seen.add(i);i=f[i];l+=1
        L.append(l)
    return L
for N in(1,2,3):
    s={i:i//4*4+(i+1)%4 for i in range(4*N)};q=0;mn=99;other=99
    for a in inv(list(range(4*N))):
        r=len(cyc({d:a[s[s[d]]] for d in s}))
        if set(cyc({d:a[s[d]] for d in s}))=={4}: q+=1;mn=min(mn,r)
        else: other=min(other,r)
    print(N,"equiquad",q,"min cycles",mn,"| other maps: min cycles",other)
