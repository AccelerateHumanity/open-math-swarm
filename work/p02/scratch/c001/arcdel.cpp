// conj arc-deletion: random k-strong digraphs with semidegree >= D=max(k+1,m-1), make them arc-minimal subject to that, test all dipaths of order m
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; int n,k,m,D; u O[16],I[16];
bool strong(u S){if(!S)return true;u s=S&-S;for(int t=0;t<2;t++){u*A=t?I:O;u v=s,f=s;while(f){int i=__builtin_ctz(f);f&=f-1;u w=A[i]&S&~v;v|=w;f|=w;}if(v!=S)return false;}return true;}
bool rec(u S,int left,int st){if(!strong(S))return false; if(left)for(int i=st;i<n;i++)if(!rec(S&~(1u<<i),left-1,i+1))return false;return true;}
bool ks(){for(int i=0;i<n;i++)if(__builtin_popcount(O[i])<k||__builtin_popcount(I[i])<k)return false;return rec((1u<<n)-1,k-1,0);}
void del(int a,int b){O[a]&=~(1u<<b);I[b]&=~(1u<<a);} void add(int a,int b){O[a]|=1u<<b;I[b]|=1u<<a;}
bool path(int v,u vis,int left){if(!left)return true; // prune: keep k-strong while deleting
 for(int w=0;w<n;w++)if((O[v]>>w&1)&&!(vis>>w&1)){del(v,w);bool g=ks()&&path(w,vis|1u<<w,left-1);add(v,w);if(g)return true;}return false;}
int main(int c,char**V){double T=atof(V[1]);mt19937 r(5);
 for(k=2;k<=4;k++)for(m=3;m<=7;m++){D=max(k+1,m-1);for(n=D+1;n<=min(13,D+7);n++){long cnt=0;auto t0=clock();
  while(clock()-t0<T*CLOCKS_PER_SEC){double p=(r()%60+30)/100.;for(int i=0;i<n;i++)O[i]=I[i]=0;
   int blk=r()%3; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){double q=p; if(blk){bool same=(i<n/2)==(j<n/2); q= blk==1?(same?1:p*.5):(same?p*.5:1);} if(r()%1000<q*1000)add(i,j);}
   for(int i=0;i<n;i++){while(__builtin_popcount(O[i])<D){int j=r()%n;if(j!=i)add(i,j);}while(__builtin_popcount(I[i])<D){int j=r()%n;if(j!=i)add(j,i);}}
   if(!ks())continue; vector<pair<int,int>>A;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(O[i]>>j&1)A.push_back({i,j});shuffle(A.begin(),A.end(),r);
   for(auto[a,b]:A)if(__builtin_popcount(O[a])>D&&__builtin_popcount(I[b])>D){del(a,b);if(!ks())add(a,b);}
   cnt++;bool ok=false;for(int s=0;s<n&&!ok;s++)ok=path(s,1u<<s,m-1);
   if(!ok){printf("COUNTER k=%d m=%d n=%d:",k,m,n);for(int i=0;i<n;i++)printf(" %x",O[i]);puts("");fflush(stdout);break;}}
  printf("k=%d m=%d n=%d tested %ld\n",k,m,n,cnt);fflush(stdout);}}}
