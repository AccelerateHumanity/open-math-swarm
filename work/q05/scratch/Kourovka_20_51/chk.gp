adm(N,r)={my(f=factor(N));for(i=1,#f~,if(f[i,2]%znorder(Mod(f[i,1],r)),return(0)));1}
minr(t)={forstep(r=3,t-1,2,if(adm(1+r*(t-r),r),return(r)));-1}
print(minr(588061)," ",minr(461009)," ",minr(283873));
forstep(r=3,15,2,print(r," ",factor(1+r*(588061-r))))
