adm(N,r)={my(f=factor(N));for(i=1,#f~,if(f[i,2]%znorder(Mod(f[i,1],r)),return(0)));1}
minr(t)={forstep(r=3,t-1,2,if(adm(1+r*(t-r),r),return(r)));-1}
setrand(7); mx=0; for(i=1,20000,t=nextprime(random(10^10)); if(t%2==0,next); m=minr(t); if(m>mx,mx=m;print(t," ",m))); print("max ",mx)
