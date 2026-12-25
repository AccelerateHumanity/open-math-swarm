from lib import *
L=[[tuple(map(int,w)) for w in l.split()[2:]] for l in open('nonample6.txt') if l.startswith('NA')]
L.sort(key=len)
for D in L:
    m=missing(D,6); print(len(D),m,' '.join(''.join(map(str,p)) for p in D) if len(D)<21 else '')
    for a in m[0]:
        for s,v in cells(D,a).items():
            if len(v)<=2:
                E=clone(D,a,6,s,1); M=addable_closure(E,7)-E
                print('   a',a,'e',len(a_edges(D,a))+sum(1 for p in D if p.index(a)>0 and (lambda i:p[:i-1]+(a,p[i-1])+p[i+1:] in set(D))(p.index(a))),'cell',sorted(s),len(v),'clone',len(E),'addable',len(M))
