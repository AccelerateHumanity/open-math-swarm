# Exact check (rational arithmetic) of a counterexample to Conjecture 1.1 of arXiv:2610.18544.
# f = 1 on [-20,20], 2 on [-4,-3] and [3,4], 0 elsewhere; phi = (1-e) 1_[-1,1]/2 + e 1_[-R,R]/(2R).
# N(x,r) = mean of f on [x-r,x+r] is c0+c1/r between breakpoints, so its suprema sit at breakpoints (or r->0).
from fractions import Fraction as Q
B=[(-20,1),(-4,2),(-3,1),(3,2),(4,1)];E=20
def I(y):
    y=max(min(y,Q(E)),Q(-E));s=Q(0);ends=[b for b,_ in B[1:]]+[E]
    for (b,h),e in zip(B,ends): s+=h*max(Q(0),min(y,Q(e))-b)
    return s
N=lambda x,r:(I(x+r)-I(x-r))/(2*r)
br=lambda x:sorted({abs(Q(b)-x) for b in (-20,-4,-3,3,4,20)}-{0})
e=Q(3,20);R=Q(10**4);tot=Q(42)
def upper(x):  # upper bound for M_phi f(x), x in the plateau with f=1 near x
    r0=br(x)[0]; S=max(N(x,r) for r in br(x)); S=max(S,Q(1))
    return max((1-e)*1+e*S, (1-e)*S+e*tot/(2*R*r0)), S
s=Q(4,3); us,S=upper(s); r=Q(4); m0=(1-e)*N(Q(0),r)+e*N(Q(0),R*r)
varf=2*2+2*(2-1)
low=2*2+2*(2-us)+2*(m0-us)
print('sup mean at s',S,'M(s)<=',us,float(us),' M(0)>=',float(m0),' Var f=',varf,' Var Mf >=',float(low)); assert low>varf
