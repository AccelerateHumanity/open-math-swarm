// caterpillars on n vertices: ps_4(X_T) at a random q mod 2^61-1; repeated values = candidate collisions
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef unsigned __int128 U;const u P=(1ULL<<61)-1;
u mul(u a,u b){U x=(U)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;}u add(u a,u b){u r=a+b;return r>=P?r-P:r;}
int n;u q[4],D[4];vector<u> V;vector<int> s;
bool canon(){for(size_t i=0,j=s.size()-1;i<j;i++,j--){if(s[i]<s[j])return true;if(s[i]>s[j])return false;}return true;}
void rec(int left,array<u,4> v){ // v: weight ending with colour c, current star not yet given leaves
 // choose size a of the next star
 for(int a=(s.empty()?2:1);a<=left;a++){array<u,4> w;u S=0;u T=0;if(!s.empty())for(u x:v)T=add(T,x);
  for(int c=0;c<4;c++){u x=s.empty()?1:add(T,P-v[c]);x=mul(x,q[c]);for(int i=1;i<a;i++)x=mul(x,D[c]);w[c]=x;S=add(S,x);}
  s.push_back(a);if(a==left){if(a>=2&&canon())V.push_back(S);}else rec(left-a,w);s.pop_back();}}
int main(int c,char**a){n=atoi(a[1]);u x=1234567890123457ULL;q[0]=1;for(int i=1;i<4;i++)q[i]=mul(q[i-1],x);u t=0;for(u y:q)t=add(t,y);for(int i=0;i<4;i++)D[i]=add(t,P-q[i]);
 V.reserve(1ULL<<max(0,n-3));rec(n,{0,0,0,0});sort(V.begin(),V.end());size_t e=0;for(size_t i=1;i<V.size();i++)e+=V[i]==V[i-1];printf("n=%d caterpillars %zu collisions %zu\n",n,V.size(),e);}
