from lib import *
src=open('t4.py').read(); s=src[src.index('s21=')+4:].split('\n')[0]; D=eval(s)
r=min(D); inv={x:i for i,x in enumerate(r)}; D={tuple(inv[x] for x in p) for p in D}
print(sorted(''.join(map(str,p)) for p in D),missing(D,6))
def deg(D,a):
    return sum(1 for p in D for i in range(len(p)-1) if a in p[i:i+2] and p[i]<p[i+1] and p[:i]+(p[i+1],p[i])+p[i+2:] in D)
for a in missing(D,6)[0]:
    print('el',a,'deg',deg(D,a))
    for s,v in cells(D,a).items():
        E=clone(D,a,6,s,1); M=addable_closure(E,7)-E
        print(sorted(s),len(v),v[0],'clone',len(E),'addable',len(M),sorted(M)[:6])
