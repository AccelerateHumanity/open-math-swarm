from s14 import *
# Folkerts' slot pattern: standard chart, with and without the extra copy X0
t=(r5-1)/2
for N,sg,R,seg,HV in charts(t):
    if set(sg)=={1}:
        ix={''.join(sorted(''.join(N[i] for i in s))):k for k,s in enumerate(seg)}
        g=lambda s:tuple(ix[''.join(sorted(x))] for x in s.split())
        n=N.index
        for perm in ('YZX','XYZ'):
            d=dict(X=(g('XBE'),(n('X'),)),Y=(g('YAB YDE'),(n('Y'),)),Z=(g('ZAF ZBD'),(n('Z'),)))
            sl=[(g('XADC'),())]+[d[p] for p in perm]+[(g('CEF'),())]
            for ex in ((),((n('X'),1),),((n('X'),2),),((n('X'),3),),((n('Y'),1),),((n('Z'),1),)):
                r=work((R,seg,sl,ex,perm)); print(perm,ex,round(r[0],5),r[1],flush=True)
