// lookahead game: gap g is filled knowing pi_1..pi_{g+t}
#include <bits/stdc++.h>
using namespace std; int m,n,t; int s[40],p[40]; long long nodes=0;
bool bad(int k,int c){int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
// evens placed: g ; odds revealed: r
bool rec(int g,int r,unsigned long long used){ nodes++;
  if(g==m-1) return true;
  if(r<m && r<g+1+t){ for(int c=1;c<=n;c+=2) if(!(used>>c&1)){p[r]=c; if(!rec(g,r+1,used|1ull<<c)) return false;} return true;}
  // place gap g (position 2g+1), then odd p[g+1] at 2g+2
  s[2*g]=p[g];
  for(int c=2;c<=n;c+=2) if(!(used>>c&1)&&!bad(2*g+1,c)){ s[2*g]=p[g]; s[2*g+1]=c; if(bad(2*g+2,p[g+1])) continue; s[2*g+2]=p[g+1]; 
     int sv[40]; memcpy(sv,p,sizeof p); bool w=rec(g+1,r,used|1ull<<c); memcpy(p,sv,sizeof p); if(w) return true;}
  return false;}
int main(int a,char**v){m=atoi(v[1]);t=atoi(v[2]);n=2*m-1;bool r=rec(0,0,0);printf("m=%d t=%d win=%d nodes=%lld\n",m,t,r,nodes);}
