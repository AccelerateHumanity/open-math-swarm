#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;int n,F;int N[16];
long f(){long t=0;static u B[256];static const u m[6]={0x5555555555555555,0x3333333333333333,0x0f0f0f0f0f0f0f0f,0x00ff00ff00ff00ff,0x0000ffff0000ffff,0xffffffff};int W=(1<<n)/64;for(int c=0;c<2;c++){fill(B,B+W,0);for(int i=0;i<n;i++){int x=c?F&~N[i]&~(1<<i):N[i];B[x>>6]|=1ull<<(x&63);}
 for(int b=0;b<6;b++)for(int w=0;w<W;w++)B[w]|=(B[w]>>(1<<b))&m[b];for(int b=6;b<n;b++)for(int w=0;w<W;w++)if(!(w>>(b-6)&1))B[w]|=B[w|1<<(b-6)];for(int w=0;w<W;w++)t+=__builtin_popcountll(B[w]);}return t;}
int main(int c,char**v){n=atoi(v[1]);F=(1<<n)-1;mt19937 g(1);long tg=2*((1L<<(n/2))+(1L<<(n-n/2))-2);map<long,int>h;auto T=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-T).count()<atof(v[2])){fill(N,N+16,0);int p=1+g()%7;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g()%8<(unsigned)p)N[i]|=1<<j,N[j]|=1<<i;
  long cur=f();double t=tg*.2;for(int it=0;it<12000;it++,t*=.9993){int i=g()%n,j=g()%n;if(i==j)continue;int s[16];copy(N,N+16,s);N[i]^=1<<j;N[j]^=1<<i;if(g()%3==0){int k=g()%n;if(k!=i&&k!=j){N[i]^=1<<k;N[k]^=1<<i;}}long w=f();if(w<=cur||exp((cur-w)/t)*4294967296.0>g())cur=w;else copy(s,s+16,N);}h[cur-tg]++;}
 printf("n=%d final slacks:",n);int k=0;for(auto&x:h){printf(" %ld(x%d)",x.first,x.second);if(++k>6)break;}puts("");}
