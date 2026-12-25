from mpmath import *
mp.dps=60
G=catalan; z=zeta
z53=nsum(lambda m: 0,[1,1])
# zeta(5,3)=sum m^-5 H^{(3)}_{m-1} ; H3_{m-1}=z(3)-hurwitz(3,m)
def dz(a,b): return nsum(lambda m: (z(b)-z(b,m))*m**-a,[1,inf],method='e') 
def dz2(a,b,N=60):
    s=mpf(0);h=mpf(0)
    for m in range(1,N): s+=h/mpf(m)**a; h+=mpf(1)/mpf(m)**b
    # tail EM on f(m)=m^-a (z(b)-z(b,m)) : z(b,m) asymptotic m^{1-b}/(b-1)+m^-b/2+sum B2k..
    # sum_{m>=N} m^-a z(b) = z(b) z(a,N); minus sum of expansions
    t=z(b)*z(a,N)-(z(a+b-1,N)/(b-1)+z(a+b,N)/2)
    for k in range(1,40): t-=bernoulli(2*k)/factorial(2*k)*rf(b,2*k-1)*z(a+b+2*k-1,N)
    return s+t
Z53=dz2(5,3)
def L(chi,q): return sum(c*z(2,mpf(r)/q) for r,c in chi)/q**2
L8=L([(1,1),(3,1),(5,-1),(7,-1)],8); L3=L([(1,1),(2,-1)],3)
g=gamma
def T(f,start,rate,n):
    N=int(62*log(10)/-log(mpf(rate)))+10
    # taylor coefs of sum via Cauchy on circle r
    r=mpf('0.2') if start==1 else mpf('0.12')
    M=100
    vals=[]
    for j in range(M):
        w=r*expjpi(mpf(2)*j/M); vals.append(fsum(f(k+w) for k in range(start,N)))
    return [factorial(m)*fsum(v*expjpi(-mpf(2)*j*m/M) for j,v in enumerate(vals))/M/r**m for m in range(n+1)]
E=lambda x: expjpi(x)
P=pi; I=mpc(0,1)
D={
'f2':(lambda x:(z(2)-psi(1,x))*g(x)**2/(2*x*g(2*x)),1,.25,[P**4/1944,mpf(29)/27*z(5),-mpf(4115)/648*z(6)-mpf(8)/3*z(3)**2,24*z(3)*z(4)+(1069*z(7)-116*z(2)*z(5))/18,-mpf(359939)/648*z(8)-128*z(3)*z(5)+32*z(2)*z(3)**2+mpf(224)/9*Z53,mpf(459385)/81*z(9)-mpf(10690)/9*z(2)*z(7)-mpf(640)/3*z(3)**3+1990*z(4)*z(5)-40*z(3)*z(6)]),
'f4':(lambda x:E(x)*(28*x*x-18*x+3)*g(x)**3/(3*x*x*(2*x-1)**3*g(3*x)),1,1/27,[-P**4/45,20*z(5)-I*P**5/45,198*z(6)-40*I*P*z(5),36*(91*z(7)-20*z(2)*z(5))-mpf(212)/315*P**7*I,16*P*I*(819*z(7)-20*P**2*z(5))-96*(243*z(8)+8*Z53),4320*(208*z(9)-91*z(2)*z(7)+10*z(4)*z(5))-P*I*(665*z(8)+16*Z53)]),
'f5':(lambda x:E(x)*(560*x**4-640*x**3+408*x*x-136*x+17)*g(x)**3/(3*x**3*(2*x-1)**4*g(3*x)),1,1/27,[180*z(5)-mpf(56)/3*P**2*z(3),392*z(3)**2-190*z(6)+4*P*I*(45*z(5)-mpf(14)/3*P**2*z(3)),240*(16*z(7)-9*z(2)*z(5)-14*z(3)*z(4))+4*P*I*(196*z(3)**2-95*z(6)),mpf(18)/5*(1711*z(8)+17360*z(3)*z(5)+2992*Z53-3920*z(2)*z(3)**2)+480*P*I*(24*z(7)-9*z(2)*z(5)-28*z(3)*z(4)),64*(392*z(3)**3-3695*z(9)-4320*z(2)*z(7)-1575*z(3)*z(6)+1215*z(4)*z(5)+P*I/40*(5899*z(8)-23520*z(2)*z(3)**2+156240*z(3)*z(5)+26928*Z53)),I*320*P*(392*z(3)**3-3695*z(9)-2880*z(2)*z(7)-4662*z(3)*z(6))]),
'f6':(lambda x:(5460*x**4-8341*x**3+4864*x*x-1280*x+128)*g(4*x-1)*g(x)**16/(256*g(2*x)**10),1,2**-12,[6*z(4),-48*z(5),356*z(6),288*(4*z(2)*z(5)-15*z(7)),12512*z(8),5760*(60*z(2)*z(7)-48*z(4)*z(5)-49*z(9)),1728*(1440*z(5)**2-1999*z(10)),241920*(885*z(11)+196*z(2)*z(9)-720*z(4)*z(7)-336*z(5)*z(6))]),
'g1':(lambda x:(10*x-1)*g(6*x+1)/((2*x+1)*mpf(512)**x*g(x+1)*g(2*x+1)*g(3*x+1)),0,432/512,[0,4*sqrt(2)*P,-256*L8]),
'g2':(lambda x:(74*x+7)*g(6*x+1)/((2*x+1)*mpf(4096)**x*g(3*x+1)*g(x+1)**3),0,1728/4096,[8,0,-48*P**2,10752*z(3)]),
'g3':(lambda x:(27*x*x+18*x+2)*g(3*x+1)**2/((2*x+1)*mpf(729)**x*g(x+1)**4*g(2*x+1)),0,4/27,[9*sqrt(3)/2/P,0,-12*sqrt(3)*P,1456*L3]),
'g4':(lambda x:(66*x*x+37*x+4)*g(3*x+1)*g(4*x+1)/((2*x+1)*mpf(729)**x*g(x+1)**3*g(2*x+1)**2),0,.5926,[27*sqrt(3)/2/P,0,-18*sqrt(3)*P,2187*L3]),
'g5':(lambda x:E(x)*(258*x*x+167*x+20)*g(3*x+1)*g(4*x+1)/((2*x+1)*mpf(729)**x*g(x+1)**3*g(2*x+1)**2),0,.5926,[27*sqrt(3)/P,27*sqrt(3)*I,-90*sqrt(3)*P,108*(81*L3-2*sqrt(3)*P**2*I)]),
'g6':(lambda x:(48*x*x+32*x+3)*g(4*x+1)**2/((2*x+1)*mpf(4096)**x*g(x+1)**2*g(2*x+1)**3),0,.25,[8*sqrt(2)/P,0,-32*sqrt(2)*P,3072*L8]),
'g7':(lambda x:(296*x*x+182*x+15)*g(4*x+1)*g(6*x+1)/((2*x+1)*mpf(2)**(14*x)*g(x+1)*g(2*x+1)**3*g(3*x+1)),0,.4219,[64/P,0,-256*P,24576*G]),
'g8':(lambda x:(88*x**3+108*x*x+36*x+3)*g(4*x+1)**2/((3*x+1)*(3*x+2)*mpf(1024)**x*g(x+1)**3*g(2*x+1)*g(3*x+1)),0,.593,[8/P,0,-16*P,1152*G]),
'g9':(lambda x:(368*x**3+400*x*x+118*x+9)*g(4*x+1)**2/((3*x+1)*(3*x+2)*mpf(4096)**x*g(x+1)**3*g(2*x+1)*g(3*x+1)),0,.4219,[16/P,0,-64*P,4608*G]),
'g10':(lambda x:E(x)*(896*x**3+992*x*x+296*x+21)*g(4*x+1)**2/((3*x+1)*(3*x+2)*mpf(2)**(14*x)*g(x+1)**3*g(2*x+1)*g(3*x+1)),0,.25,[32/P,32*I,-256*P,64*(288*G-11*P**2*I)]),
'g11':(lambda x:(360*x**3+612*x*x+230*x+15)*g(6*x+1)**2/((3*x+1)*(3*x+2)*mpf(2)**(15*x)*g(x+1)*g(2*x+1)*g(3*x+1)**3),0,.86,[32*sqrt(2)/P,0,-128*sqrt(2)*P,18432*L8]),
'g12':(lambda x:E(x)*(28*x*x+10*x+1)*g(2*x+1)**6*g(3*x+1)/((6*x+1)*mpf(64)**x*g(x+1)**9*g(6*x+1)),0,.05,[3/P,3*I,-12*P,288*G-30*P**2*I,I*1152*P*G]),
'g13':(lambda x:E(x)*(20*x*x+8*x+1)*g(2*x+1)**5/(mpf(4096)**x*g(x+1)**10),0,.26,[8/P**2,8*I/P,-16,-32*P*I,256*P**2,64*(17*P**3*I-840*z(3))]),
}
import sys
for n in (sys.argv[1:] or D):
    f,s,r,ex=D[n]
    c=T(f,s,r,len(ex)-1)
    print(n,flush=True)
    for m,(a,b) in enumerate(zip(c,ex)):
        d=a-b
        print('  ',m,'OK' if abs(d)<1e-15 else 'im-OK' if abs(im(d))<1e-15 else 're-OK, im %s vs claimed %s'%(nstr(im(a),25),nstr(im(b),25)) if abs(re(d))<1e-15 else 'BAD %s vs %s'%(nstr(a,25),nstr(b,25)))
