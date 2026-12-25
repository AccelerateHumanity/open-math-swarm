#include <bits/stdc++.h>
typedef long long ll; using namespace std;
int main(){ for(ll A=1;A<=1500;A++)for(ll v=1;v<A;v++){ ll q=A*(v+1),k=A-v; // u = q(w+1)/(k w+q)
 for(ll w=A+1;w<=6000;w++){ ll d=k*w+q,n=q*(w+1); if(n%d)continue; ll u=n/d,r=v+w-u-A+1; if(r<1)continue; ll m=u*v*w; if(m%(A*r))continue; printf("%lld %lld %lld %lld %lld %lld\n",A,v,w,u,r,m/(A*r));}}}
