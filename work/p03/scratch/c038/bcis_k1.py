# main term of BCIS Conjecture 1 (arXiv 2611.05000), k=1, by numerical contour integration
import mpmath as mp
mp.mp.dps=30
def M(T,z):
    L=mp.log(T)
    def I(u,v):
        return T**((u-v)/2)*(v-u-z)*(1/u+1/(v-z)-L/2)*(1/(u+z)+1/v+L/2)/(z*u*v)
    R=2
    f=lambda a,b: I(R*mp.expj(a),R*mp.expj(b))*(1j*R*mp.expj(a))*(1j*R*mp.expj(b))
    val=mp.quad(lambda a: mp.quad(lambda b: f(a,b),[0,mp.pi,2*mp.pi]),[0,mp.pi,2*mp.pi])
    return val/(2j*mp.pi)**2
for T in [1e6,2e6,1e12,2e12]:
    z=mp.mpf(3)/mp.log(T)/2+1j
    print(T, M(T,z), M(2*T,z), abs(M(2*T,z)-M(T,z)), 'allowed ~ (logT)^(xi-c)')
