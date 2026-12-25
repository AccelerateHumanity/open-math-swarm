#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 L;
ll G(ll a,ll b,ll Lim){ // a large, b small: iterate x ≡ x0 mod b
  ll invb=0; // solve a x ≡ n mod b
  ll ia=0; for(ll t=0;t<b;t++) if((a%b)*t%b==1%b){ia=t;break;}
  for(ll n=Lim;n>=0;n--){ ll x0=((n%b)*ia)%b; bool ok=false;
    for(ll x=x0;(L)a*x<=n;x+=b){ ll y=(n-a*x)/b; if(std::gcd(x,y)==1){ok=true;break;} } if(!ok) return n;} return -1;}
int main(int argc,char**argv){ ll a=atoll(argv[1]),b=atoll(argv[2]),c=atoll(argv[3]); ll K=atoll(argv[4]);
  ll g1=G(a,b,K*a*b), g2=G(a,c,K*a*c);
  printf("a=%lld b=%lld c=%lld g(a,b)=%lld (%.2f ab) g(a,c)=%lld (%.2f ac) ratio=%.4f\n",a,b,c,g1,(double)g1/a/b,g2,(double)g2/a/c,(double)g2/g1);}
