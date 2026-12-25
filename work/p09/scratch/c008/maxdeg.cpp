// is there A in symplectic F_2^{2k} (optionally doubled), |A|=M+s, with every vertex nonorthogonal to < M/2 others?
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]),dbl=atoi(v[2]);double sec=atof(v[3]);mt19937 g(atoi(v[4]));int P=1<<2*k,V=P<<dbl,M=1<<(k+dbl);
 vector<vector<char>>B(V,vector<char>(V));for(int i=0;i<V;i++)for(int j=0;j<V;j++){int a=i&(P-1),b=j&(P-1),m=(1<<k)-1;B[i][j]=(__builtin_popcount((a>>k)&(b&m))+__builtin_popcount((a&m)&(b>>k)))&1;}
 for(int s=1;s<=M;s++){int N=M+s,bm=1e9,bc=0;auto T=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-T).count()<sec){vector<int>p(V);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);vector<int>d(V,0);for(int i=0;i<N;i++)for(int j=0;j<V;j++)d[j]+=B[p[i]][j];
   double beta=log(2.0)*(M>=16?0.8:1.5);vector<double>E(2*V+2);for(int i=0;i<=2*V;i++)E[i]=exp(beta*(i-M/2));
   double cur=0;for(int i=0;i<N;i++)cur+=E[d[p[i]]];double t=cur/N;
   for(int it=0;it<30000;it++,t*=.9996){t=max(t,.02);int i=g()%N,j=N+g()%(V-N),a=p[i],b=p[j];double nw=0;for(int x=0;x<N;x++){int q=x==i?b:p[x];nw+=E[d[q]+B[b][q]-B[a][q]];}
    if(nw<=cur||exp((cur-nw)/t)*4294967296.0>g()){cur=nw;swap(p[i],p[j]);int mx=0,ct=0;for(int x=0;x<V;x++)d[x]+=B[b][x]-B[a][x];for(int x=0;x<N;x++){if(d[p[x]]>mx)mx=d[p[x]],ct=0;ct+=d[p[x]]==mx;}if(mx<bm)bm=mx,bc=ct;else if(mx==bm)bc=min(bc,ct);}}}
  printf("n=%d M=%d s=%d min maxdeg=%d (count %d) M/2=%d %s\n",2*k+1+dbl,M,s,bm,bc,M/2,bm<M/2?"BELOW":"");fflush(stdout);}}
