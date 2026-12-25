// structure of near-extremal words: for each n, over words with x>=4,n-x>=4, list max number of runs among words with count<=target+slack
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; int n,sl,P[64],sp,maxt; u stk[4096]; map<int,map<int,long>> H;
int T(int x){return (x+2)/4+(n-x+2)/4;}
void rec(int len,u w,int a){ if(len==n){ if(a>=4&&a<=n-4&&sp<=T(a)+sl){ int r=1+__builtin_popcountll((w^(w>>1))&((1ULL<<(n-1))-1)); H[sp-T(a)][r]++; } return;}
 for(int c=0;c<2;c++){ if(!len&&c) continue; u v=w<<1|c;int L=len+1;P[L]=a+c;int s0=sp; for(int m=1;2*m<=L&&sp<=maxt;m++) if(2*P[L-m]==P[L]+P[L-2*m]){u h=(v&((1ULL<<2*m)-1))|(1ULL<<(2*m)); if(find(stk,stk+s0,h)==stk+s0) stk[sp++]=h;} if(sp<=maxt) rec(L,v,a+c); sp=s0; } }
int main(int c,char**v){ sl=atoi(v[3]); for(n=atoi(v[1]);n<=atoi(v[2]);n+=1){ H.clear(); maxt=0; for(int x=4;x<=n-4;x++) maxt=max(maxt,T(x)+sl); rec(0,0,0); printf("n=%d",n); for(auto&p:H){printf(" | excess %d:",p.first); for(auto&q:p.second) printf(" %druns:%ld",q.first,q.second);} puts(""); fflush(stdout);} }
