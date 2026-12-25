// search positive a,b,c,t: t^3+a^3=(t-1)^3+b^3=(t-2)^3+c^3, u=t-1, t<=T
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 L;
int main(int argc,char**argv){ ll T=atoll(argv[1]); L lim=(L)6*T*T+2; long long found=0,cand=0;
 for(ll a=1; (L)3*a*a < lim; a++){
  for(ll m=1;;m++){ L D=(L)m*(3*(L)a*a+3*(L)a*m+(L)m*m); if(D>lim)break; if((D-2)%6) continue; L s=(D-2)/6; ll u=(ll)sqrtl((long double)s); while((L)u*u>s)u--; while((L)(u+1)*(u+1)<=s)u++; if((L)u*u!=s) continue; if(u<0) continue; cand++;
    // need b>0 with b^3-a^3=3u^2+3u+1
    L E=(L)3*u*u+3*u+1; long double bb=cbrtl((long double)a*a*a+(long double)E); ll b=llroundl(bb); bool ok=false; for(ll bt=b-2;bt<=b+2;bt++){ if(bt<=0)continue; if((L)bt*bt*bt-(L)a*a*a==E){ok=true;b=bt;} }
    if(ok){ found++; printf("SOLUTION t=%lld a=%lld b=%lld c=%lld\n",u+1,a,b,a+m); fflush(stdout);} }
 }
 printf("T=%lld candidates(c-part ok)=%lld solutions=%lld\n",T,cand,found);
}
