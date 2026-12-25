from lib import *
L=[[tuple(map(int,w)) for w in l.split()[2:]] for l in open('nonample6.txt') if l.startswith('NA')]
L.sort(key=len)
def deg(D,a):
    S=set(D);return sum(1 for p in D for i in range(len(p)-1) if a in p[i:i+2] and p[i]<p[i+1] and p[:i]+(p[i+1],p[i])+p[i+2:] in S)
for k,D in enumerate(L):
    m=missing(D,6); assert is_maximal(D,6) and connected(D)
    print(k,len(D),m,' '.join(''.join(map(str,p)) for p in D) if len(D)<21 else '')
    for a in range(6):
        r=[]
        for s,v in cells(D,a).items():
            E=clone(D,a,6,s,1); M=addable_closure(E,7)-E; r.append((len(v),len(E),len(M)))
        r.sort(key=lambda x:(x[2],x[1]))
        print('   ','*' if a in m[0] else ' ',a,'deg',deg(D,a),'(cell,clone,addable)',r[:3])
