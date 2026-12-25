import sys, itertools
from pysat.solvers import Minisat22
def sols(n):
    v=lambda i:i%n+1; s=Minisat22()
    for x in range(n):
        for y in range(n): s.add_clause([-v(x),-v(y),v(x+y),v(x-y)])
    s.add_clause([v(0)])
    while s.solve():
        m=s.get_model();S=frozenset(i for i in range(n) if m[i]>0); yield S
        s.add_clause([-(i+1) if m[i]>0 else i+1 for i in range(n)])
props={}
def chk(name,val):
    props.setdefault(name,[0,None])
    if not val and props[name][1] is None: props[name][1]=ctx
    props[name][0]+= (not val)
for n in range(3,int(sys.argv[1])+1):
    for S in sols(n):
        A=[x for x in S if (-x)%n not in S]
        for a in A:
            tops=[t for t in S if (t+a)%n not in S]; bots=[t for t in S if (t-a)%n not in S]
            ctx=(n,sorted(S),a)
            for t in tops:
                chk("top->a-t top",(a-t)%n in tops)
                chk("top->a-t bot",(a-t)%n in bots)
                chk("top-> -t in S",(-t)%n in S)
            for s_ in bots:
                chk("bot->a-s top", (a-s_)%n in tops)
                chk("bot-> -s in S", (-s_)%n in S)
            for x in S:
                chk("x,x+a in S => x+2a in S", not((x+a)%n in S) or (x+2*a)%n in S)
                chk("2a-x in S or ...", (2*a-x)%n in S or (x-a)%n in S)
for k,v in props.items(): print(k,v)
