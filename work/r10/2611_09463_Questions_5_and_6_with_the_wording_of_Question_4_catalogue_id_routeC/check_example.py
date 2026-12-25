# Sanity check of the sufficiency construction on the example
#   X = { f in C[0,1] : f(a_n) = f(b_n)/n, n=2..T }   (finite truncation of the example)
# F(x)(y) = x(y) + p_y(x(y)),  p_y = (1-sum tau_n(y)) theta(y) s + sum tau_n(y) p_{b_n}(n .)/n
import random, math
random.seed(1)
T=7
a={n:1-2.0**-n for n in range(2,T+1)}
b={2:0.1,3:a[2]+0.004,4:0.35,5:a[2]-0.003,6:0.6,7:a[3]+0.002}   # some b_n lie inside bumps on purpose
w={n:0.02*2.0**-(n-2)*2 for n in a}
tau=lambda n,y:max(0.,1-abs(y-a[n])/w[n])
theta=lambda y:min(1.,4*(1-y)*2)
s=lambda t:0.9*math.sin(2*math.pi*t)/(2*math.pi)
def p(y,t):
    r=theta(y)*s(t); 
    for n in a:
        c=tau(n,y)
        if c>0: r=(1-c)*theta(y)*s(t)+c*p(b[n],n*t)/n
    return r
grid=sorted(set([i/400 for i in range(401)]+list(a.values())+list(b.values())+[a[n]+d*w[n] for n in a for d in(-1,-.5,.5,1)]))
def elem():
    K=[(random.uniform(-3,3),random.randint(0,9),random.uniform(0,6)) for _ in range(4)]
    h=lambda y:(1-y)*sum(c*math.cos(k*y+q) for c,k,q in K)
    def f(y):
        for n in a:
            c=tau(n,y)
            if c>0: return (1-c)*h(y)+c*f(b[n])/n
        return h(y)
    return [f(y) for y in grid]
F=lambda x:[v+p(y,v) for y,v in zip(grid,x)]
ix={y:i for i,y in enumerate(grid)}
bad=rel=noniso=0;hist={}
for _ in range(1500):
    x,y=elem(),elem(); q=random.random()
    if q<.6: y=[u+(v-u)*random.choice([.05,.1,.2,.3]) if 0 else u+(v-u)*q/2 for u,v in zip(x,y)]
    X,Y=F(x),F(y)
    d=max(abs(u-v) for u,v in zip(x,y)); e=max(abs(u-v) for u,v in zip(X,Y))
    bad+= math.floor(d)!=math.floor(e); noniso+= abs(d-e)>1e-3
    rel=max(rel,max(abs(X[ix[a[n]]]-X[ix[b[n]]]/n) for n in a)); hist[math.floor(d)]=hist.get(math.floor(d),0)+1
print("floor mismatches",bad,"max relation error of F(x)",rel,"pairs with changed distance",noniso,"floors",sorted(hist.items()))
