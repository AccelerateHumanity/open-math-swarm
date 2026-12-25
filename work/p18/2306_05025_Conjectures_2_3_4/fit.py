from sympy import *
exec(open('tails3.py').read().split('o,R,_=run')[0])
def data(a,b,c,d,M=9):
    o,R,consts=run(a,b,c,d,M)
    rows=[]
    for n,pc,rc,pt in o:
        if n<1: continue
        pc=pc+[0]*(3-len(pc)); rc=rc+[0]*(4-len(rc))
        u=pc[2]; v=rc[2]; w=rc[3]
        X,Y=pt
        rows.append((n,X,Y,u,v,w))
    return rows,consts
for (a,b,c,d) in [(2,5,4,9),(1,1,0,1),(0,3,-1,2)]:
    rows,consts=data(a,b,c,d,8)
    print('=== curve',(a,b,c,d),'A,B,C,D,F,G=',consts)
    for n,X,Y,u,v,w in rows:
        print(' n',n,'v+2b^2X=',simplify(v+2*b*b*X))
    # fit u*X^2 = c0+c1X+c2X^2+c3X^3+c4Y+c5XY
    cs=symbols('c0:6')
    eqs=[]
    for n,X,Y,u,v,w in rows[1:]:
        eqs.append(Eq(u*X**2, cs[0]+cs[1]*X+cs[2]*X**2+cs[3]*X**3+cs[4]*Y+cs[5]*X*Y))
    sol=solve(eqs[:6],cs,dict=True)
    print(' u-fit:',sol)
    if sol:
        s=sol[0]
        print('  check extra:',[simplify((u*X**2-(s.get(cs[0],cs[0])+s.get(cs[1],cs[1])*X+s.get(cs[2],cs[2])*X**2+s.get(cs[3],cs[3])*X**3+s.get(cs[4],cs[4])*Y+s.get(cs[5],cs[5])*X*Y))) for n,X,Y,u,v,w in rows[1:]])
    eqs=[]
    for n,X,Y,u,v,w in rows[1:]:
        eqs.append(Eq(w*X**2, cs[0]+cs[1]*X+cs[2]*X**2+cs[3]*X**3+cs[4]*Y+cs[5]*X*Y))
    sol2=solve(eqs[:6],cs,dict=True)
    print(' w-fit:',sol2)
    if sol2:
        s=sol2[0]
        print('  check extra:',[simplify((w*X**2-(s.get(cs[0],cs[0])+s.get(cs[1],cs[1])*X+s.get(cs[2],cs[2])*X**2+s.get(cs[3],cs[3])*X**3+s.get(cs[4],cs[4])*Y+s.get(cs[5],cs[5])*X*Y))) for n,X,Y,u,v,w in rows[1:]])
