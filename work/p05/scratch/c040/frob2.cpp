#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll G(ll a,ll b,ll L){ ll inva=0; for(ll t=0;t<a;t++) if((b*t)%a==1){inva=t;break;}
  for(ll n=L;n>=0;n--){ ll y0=((n%a)*inva)%a; bool ok=false;
    for(ll y=y0;b*y<=n;y+=a){ ll x=(n-b*y)/a; if(std::gcd(x,y)==1){ok=true;break;} } if(!ok) return n;} return -1;}
int main(int argc,char**argv){ ll a=atoll(argv[1]); ll B=atoll(argv[2]); double c=atof(argv[3]); double mn=1e9;
 for(ll b=a+1;b<=B;b++){ if(gcd(a,b)!=1) continue; ll g=G(a,b,(ll)(c*a*b)); double r=(double)g/(a*b-a-b); if(r<mn+0.05){ if(r<mn) mn=r; if(b%1==0 && r<4.6) printf("a=%lld b=%lld g=%lld g/f=%.4f g/ab=%.3f\n",a,b,g,r,(double)g/(a*b)); }}
 printf("min %f\n",mn);}
