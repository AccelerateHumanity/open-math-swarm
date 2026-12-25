from trans import *
R={'UM=M+D+U':{'UM':1,'M':-1,'D':-1,'U':-1},
'UDM=UM+DM+UD-U+D-1':{'UDM':1,'UM':-1,'DM':-1,'UD':-1,'U':1,'D':-1,'':1},
'UDD=UD+DUD-DU':{'UDD':1,'UD':-1,'DUD':-1,'DU':1}}
for nm,st in(('A',stepA),('B',stepB)):
    lev={()};allS={()}
    for i in range(6):
        lev={x for s in lev for t in 'MDU' for x in st(s,t)}-{'E'}; allS|=lev
    for r,c in R.items():
        bad=[]
        for s in sorted(allS,key=lambda s:(len(s),s)):
            tot=Counter()
            for w,m in c.items():
                for x,k in run(st,w,Counter({s:1})).items(): tot[x]+=m*k
            tot={x:k for x,k in tot.items() if k}
            if tot: bad.append((s,tot))
        print(nm,r,'states',len(allS),'bad',len(bad),bad[:6])
