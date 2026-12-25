// stdin graph6 (n<=62) connected graphs; prints those NT-balanced; flags non-ultra
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int main(){string s;long tot=0,nt=0,bad=0;while(getline(cin,s)){tot++;int n=s[0]-63;U A[64]={0};int k=0;
for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1){A[i]|=1ULL<<j;A[j]|=1ULL<<i;}
static int d[64][64];for(int u=0;u<n;u++){U seen=1ULL<<u,f=seen;int l=0;while(f){U g=0;for(U t=f;t;t&=t-1){int x=__builtin_ctzll(t);d[u][x]=l;g|=A[x];}f=g&~seen;seen|=f;l++;}}
bool ok=true,ul=true;for(int u=0;u<n&&ok;u++)for(int v=0;v<u&&ok;v++){int h[129]={0};int c=0;for(int x=0;x<n;x++){int e=d[u][x]-d[v][x];c+=(e>0)-(e<0);h[64+e]++;}if(c)ok=false;else for(int i=1;i<64;i++)if(h[64+i]!=h[64-i])ul=false;}
if(ok){nt++;if(!ul){bad++;cout<<s<<"\n";}}}
cerr<<"graphs "<<tot<<" NT "<<nt<<" nonultra "<<bad<<endl;}
