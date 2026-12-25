import numpy as np
worst=[]
for n in range(5,301):
    mu=np.exp(2j*np.pi/n)
    F=lambda k,m: sum(mu**(s*k) for s in range(m+1))
    for m in range(1,n):
        if 2*(m+1)>=n: break
        p=m+1
        ts=np.sin(np.pi*m/n)/(2*np.cos(np.pi/n)*np.sin(np.pi*(m+1)/n))
        tau=np.linspace(ts,1,401)
        def c(j):
            A=1-mu**(p*(j+1)); B=F(j+1,m)-F(1,m); C=mu**(p*(j+1))-mu**p
            return -2/n*np.sin(np.pi*p/n)*np.imag(A/(B+tau*C))
        # sanity c1 at tau slightly below ts positive
        for j in range(2,n//2+1):
            s=c(j)+c(n-j)
            mx=s.max()
            # normalized
            worst.append((mx/ (abs(s).max()+1e-300), n,m,j,mx, tau[s.argmax()]))
worst.sort(reverse=True)
for w in worst[:15]: print(w)
