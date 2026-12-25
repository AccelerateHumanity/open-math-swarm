from lib import *
random.seed(5)
def greedy_extend(D,n):
    D=set(D); add=[]
    while True:
        C=addable_closure(D,n)-D
        if not C: return D,add
        # prefer orders adjacent to D
        r=random.choice(sorted(C)); D.add(r); add.append(r)
cnt=0
while cnt<3:
    D=random_pp(6); m=missing(D,6)
    if not m: continue
    cnt+=1
    for a in m[0]:
        cs=cells(D,a)
        for s in sorted(cs,key=lambda s:len(cs[s]))[:4]:
            E=clone(D,a,6,s,1); C=addable_closure(E,7)-E
            F,add=greedy_extend(E,7)
            print(len(D),m,a,'cell',sorted(s),len(cs[s]),'clone',len(E),'addable',len(C),'ext',len(F),connected(F),missing(F,7))
