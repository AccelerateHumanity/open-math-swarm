// min odd pairs over families of M+s even sets. space F_2^{2k}, symplectic; n=2k+1 (dbl=0) or n=2k+2 (dbl=1, each point twice)
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]),dbl=atoi(v[2]);double sec=atof(v[3]);mt19937 g(atoi(v[4]));int P=1<<2*k,V=P<<dbl,M=1<<(k+dbl);
 auto om=[&](int a,int b){a&=P-1;b&=P-1;int x=a>>k,y=a&((1<<k)-1),z=b>>k,w=b&((1<<k)-1);return (__builtin_popcount(x&w)+__builtin_popcount(y&z))&1;};
 vector<vector<char>>B(V,vector<char>(V));for(int i=0;i<V;i++)for(int j=0;j<V;j++)B[i][j]=om(i,j);
 int lim=M+4;for(int s=1;s<=lim&&M+s<=V;s++){int N=M+s;long best=1e9;auto T=chrono::steady_clock::now();int runs=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-T).count()<sec){runs++;vector<int>p(V);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);vector<int>d(V,0);for(int i=0;i<N;i++)for(int j=0;j<V;j++)d[j]+=B[p[i]][j];long op=0;for(int i=0;i<N;i++)op+=d[p[i]];op/=2;
   double t=M/3.0;int st=60000;double cool=pow(.15/t,1.0/st);
   for(int it=0;it<st&&N<V;it++,t*=cool){int i=g()%N,j=N+g()%(V-N);int a=p[i],b=p[j];int dl=d[b]-B[a][b]-d[a];if(dl<=0||exp(-dl/t)*4294967296.0>g()){op+=dl;swap(p[i],p[j]);for(int x=0;x<V;x++)d[x]+=B[b][x]-B[a][x];best=min(best,op);}}}
  printf("k=%d dbl=%d n=%d M=%d s=%d best=%ld conj=%d runs=%d %s\n",k,dbl,2*k+1+dbl,M,s,best,s*M/2,runs,best<s*M/2?"BELOW":"");fflush(stdout);}}
