// words with smooth density profile: number of distinct vectors (inequivalent squares) and distinct words, relative to n/4
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
void go(const string&s,const char*nm){int n=s.size();vector<int>f(n+1);vector<U>H(n+1),P(n+1,1);for(int i=0;i<n;i++){f[i+1]=f[i]+(s[i]=='b');H[i+1]=H[i]*1000000007ULL*3+s[i];P[i+1]=P[i]*1000000007ULL*3;}
 long V=0,W=0;int rows=0;for(int m=1;2*m<=n;m++){vector<int>k;vector<U>h;for(int x=0;x+2*m<=n;x++)if(f[x]+f[x+2*m]==2*f[x+m]){k.push_back(f[x+m]-f[x]);h.push_back(H[x+2*m]-H[x]*P[2*m]);}
  sort(k.begin(),k.end());V+=unique(k.begin(),k.end())-k.begin();sort(h.begin(),h.end());W+=unique(h.begin(),h.end())-h.begin();rows+=!k.empty();}
 printf("%s n=%d vectors/(n/4)=%.3f words/(n/4)=%.3f rows=%d\n",nm,n,V/(n/4.),W/(n/4.),rows);}
int main(){for(int n:{100,400,1600,6400}){for(int t=0;t<5;t++){string s;double prev=0;for(int x=1;x<=n;x++){double u=x/(double)n,F=t==0?u*u/2:t==1?u*u*u/3:t==2?(exp(3*u)-1)/3/exp(3):t==3?u*u/4:1-cos(u*1.57);F*=n;s+=(floor(F)>floor(prev))?'b':'a';prev=F;}const char*nm[]={"linear","quad","exp","halflinear","sin"};go(s,nm[t]);}}}
