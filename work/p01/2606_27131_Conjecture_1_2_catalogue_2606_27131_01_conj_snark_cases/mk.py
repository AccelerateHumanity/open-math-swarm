# builds solution.lean from template.lean and gen.out
import re,os
d=os.path.dirname(os.path.abspath(__file__));g=dict(l.split(' ',1) for l in open(d+'/gen.out').read().splitlines() if not l.startswith(('nodes','orig')))
t=open(d+'/template.lean').read()
deg2=eval(g['deg2']);vp=eval(g['vpre'])
sub={k:g[k].strip() for k in('eu','ev','mask','epre','col4','cols')}
sub['vp3']='['+', '.join(f"({p}, {'true' if i in deg2 else 'false'})" for i,p in enumerate(vp))+']'
sub['vp2']='['+', '.join(f"({p}, false)" for i,p in enumerate(vp))+']'
for k,v in sub.items(): t=t.replace('@'+k+'@',v.replace('], ','], ').replace('), (','),\n  (') if k.startswith('vp') else re.sub(r'(.{60,85}?, )',r'\1\n  ',v))
open(d+'/solution.lean','w').write(t)
eu,ev=eval(g['eu']),eval(g['ev'])
E=list(zip(eu,ev))
v=next(v for v in range(25) if sum(v in e for e in E)==3 and not any(v in E[i] and 15 in E[i] for i in range(35)) and v!=15)
tri=[i for i in range(35) if v in E[i]]
t=open(d+'/solution.lean').read().replace('(@tri@)',str(tuple(tri))).replace('@pairs@',re.sub(r'(.{60,80}?\), )',r'\1\n    ',str(E)))
c=[i for i in range(35) if 15 in E[i]]
t=t.replace('((0 : Fin 35), (1 : Fin 35), (2 : Fin 35))',f'(({c[0]} : Fin 35), ({c[1]} : Fin 35), ({c[2]} : Fin 35))')
open(d+'/solution.lean','w').write(t)
