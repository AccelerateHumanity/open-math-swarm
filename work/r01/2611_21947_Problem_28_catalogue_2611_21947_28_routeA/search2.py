# As search.py, but each t_i has a random positive lower bound tau_i (sum tau_i = rho in [.5,.97]),
# so that no plank can disappear.  Usage: search2.py n seconds seed outdir
import sys,os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'search.py')).read().split("t0=time.time()")[0]
exec(src)
t0=time.time(); vals=[]; mins=[]; used=[]; fail=0; best=9
while time.time()-t0<T:
    rho=rng.uniform(.5,.97); tau=rho*(0.5/n+0.5*rng.dirichlet(np.ones(n)*3)); 
    a,b=[(1,1),(.3,.3),(.2,.6),(3,3)][rng.integers(4)]
    x=np.concatenate([rng.beta(a,b,size=nf),rng.uniform(.2,.8,n),np.maximum(tau,1.05*rng.dirichlet(np.ones(n)*3)),rng.dirichlet(np.ones(n)*rng.choice([.3,1,5]),size=m).ravel()])
    bd=[(0,1)]*nf+[(-.5,1.5)]*n+[(a,1.5) for a in tau]+[(0,1)]*(m*n)
    r=minimize(lambda x:x[nf+n:nf+2*n].sum(),x,jac=lambda x:g,constraints=cons,bounds=bd,method='SLSQP',options=dict(maxiter=500,ftol=1e-11))
    viol=max(0,-con(r.x).min(),abs(Aeq@r.x-1).max())
    if viol<1e-7:
        F,c,t,L=unpack(r.x)
        vals.append(r.fun); mins.append(t.min()); used.append((L>1e-3).sum(1).mean())
        if r.fun<best: best=r.fun; np.save(sys.argv[4]+f'/b2_{n}_{seed}.npy',r.x)
    else: fail+=1
v=np.array(vals); print(n,seed,'ok',len(v),'failed',fail,'min %.12f'%v.min(),'n<1-1e-6:',(v<1-1e-6).sum(),'at1(1e-5):',(abs(v-1)<1e-5).sum(),'quant',np.quantile(v,[.1,.5,.9]).round(4),'min t: least %.3f median %.3f'%(min(mins),np.median(mins)),'mean support of lambda %.2f'%np.mean(used))
