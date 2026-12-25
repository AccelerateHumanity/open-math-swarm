import sys; sys.argv=['x','none']
exec(open('sun.py').read().split('import sys')[0])
mp.dps=30
for n in ['f5','g1','g2','g3','g7','g11']:
    f,s,r,ex=D[n]
    c=T(f,s,r,len(ex)-1)
    print(n,[nstr(a,15) for a in c]); print('  claim',[nstr(b,15) for b in ex])
    print('  direct sum f(k)', nstr(nsum(lambda k: f(k),[s,inf]) if n!='f5' else fsum(f(k) for k in range(1,80)),15))
