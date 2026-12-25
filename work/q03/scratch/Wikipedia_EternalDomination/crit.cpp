// reads graph6 of H; keeps H with theta(H-v)<theta(H) for all v; prints n theta alpha gamma_inf g6
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U a[16];
int main(int c,char**v){string s;int only=c>1;while(getline(cin,s)){n=s[0]-63;fill(a,a+16,0);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)a[i]|=1u<<j,a[j]|=1u<<i;
 U F=(1u<<n)-1; static unsigned char cl[1<<12],th[1<<12]; cl[0]=1;th[0]=0;
 for(U S=1;S<=F;S++){int i=__builtin_ctz(S);U R=S&(S-1);cl[S]=cl[R]&&!(R&~a[i]);}
 for(U S=1;S<=F;S++){U l=S&-S,R=S^l;int b=99;for(U T=R;;T=(T-1)&R){if(cl[T|l])b=min(b,1+th[R^T]);if(!T)break;}th[S]=b;}
 bool ok=1;for(int i=0;i<n;i++)if(th[F^(1u<<i)]>=th[F])ok=0; if(!ok)continue;
 int al=0;for(U S=1;S<=F;S++){bool in=1;for(int i=0;i<n;i++)if(S>>i&1&&(a[i]&S))in=0;if(in)al=max(al,__builtin_popcount(S));}
 int g=0;for(int m=al;;m++){vector<char>f(F+1,0);for(U S=0;S<=F;S++)f[S]=__builtin_popcount(S)==m;bool ch=1;while(ch){ch=0;for(U S=0;S<=F;S++)if(f[S])for(int w=0;w<n;w++)if(!(S>>w&1)){bool r=0;for(int u=0;u<n;u++)if(S&a[w]&(1u<<u))if(f[(S^(1u<<u))|1u<<w]){r=1;break;}if(!r){f[S]=0;ch=1;break;}}}
  if(count(f.begin(),f.end(),1)){g=m;break;}}
 printf("%d %d %d %d %s\n",n,(int)th[F],al,g,s.c_str());}}
