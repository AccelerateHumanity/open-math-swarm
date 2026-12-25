from exact import *
import re
bad=0;cnt=0
for l in open('common_small.txt'):
    w=re.match(r'n(\d+) k(\d+) r(\d+) (\S+)\s+1st (\d+) d(\d+) c(\d*)p(\d*)  2nd (\d+) d(\d+) c(\d*)p(\d*)',l)
    if not w: continue
    g=w.groups();n,k,r=map(int,g[:3])
    for v,d,c,p in ((g[4],g[5],g[6],g[7]),(g[8],g[9],g[10],g[11])):
        cnt+=1; bad+= M(poly(map(int,c),map(int,p)),int(d),n,k,r)!=int(v)
    allv=sorted([M(poly(c,p),d,n,k,r) for d in range(1,k+1) for c,p in types(d,n-k)],reverse=True)
    bad+= allv[0]!=int(g[4]) or allv[1]!=int(g[8])
print('compared',cnt,'bad',bad)
