// state: A in [0,N), T in [0,2N). B={b: |(A+b)\T|<=D}. maximise |A|+min(|A|,|B|)-|T|.
// conjecture 1.10  <=>  value <= floor(5D/2)+1.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
u s; inline u rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s;} inline double U(){return (rn()>>11)*0x1p-53;}
int main(int c,char**v){int D=atoi(v[1]);double secs=atof(v[2]);s=atoll(v[3])*0x9E3779B97F4A7C15ULL+1;for(int i=0;i<9;i++)rn();
 int thr=5*D/2+2;map<int,int>hist;int gbest=-99;auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
  int N=(int)(D*(1.6+U()*5))+3,M=2*N,off=N; // b in [-N+1, 2N)
  vector<char>A(N),T(M);vector<int>miss(3*N+1,0);
  double pa=0.4+0.6*U(),pt=0.4+0.6*U();for(auto&x:A)x=U()<pa;for(auto&x:T)x=U()<pt;
  int m=0,t=0;for(char x:A)m+=x;for(char x:T)t+=x;
  auto isT=[&](int i){return i>=0&&i<M&&T[i];};
  for(int b=-N;b<=2*N;b++)for(int a=0;a<N;a++)if(A[a]&&!isT(a+b))miss[b+off]++;
  double w1=0.6*U(),w2=w1*w1;vector<double>g(N+5,0);for(int i=0;i<=N;i++)g[i]=i<=D?1:pow(w1,i-D);
  auto val=[&](double&soft){int n=0;double q=0;for(int x:miss){n+=x<=D;q+=g[x];}soft=m+min((double)m,q)-t; if(n==0){soft-=10+t;return -99;} return m+min(m,n)-t;};
  double cur;int best=val(cur);long IT=60000L+rn()%400000;double T0=0.8+U(),T1=0.12;vector<char>bA,bT;
  for(long it=0;it<IT;it++){double tp=T0*pow(T1/T0,(double)it/IT);
   auto fA=[&](int a){int d=A[a]?-1:1;A[a]^=1;m+=d;for(int b=-N;b<=2*N;b++)if(!isT(a+b))miss[b+off]+=d;};
   auto fT=[&](int x){int d=T[x]?1:-1;T[x]^=1;t-=d;for(int a=0;a<N;a++)if(A[a])miss[x-a+off]+=d;};
   int k=rn()%4;int p=-1,q=-1,r=-1,z=-1;
   if(k==0)p=rn()%N;else if(k==1)r=rn()%M;else if(k==2){p=rn()%N;q=U()<.5?(p+1)%N:rn()%N;if(p==q||A[p]==A[q])continue;}else{r=rn()%M;z=U()<.5?(r+1)%M:rn()%M;if(r==z||T[r]==T[z])continue;}
   auto ap=[&]{if(p>=0)fA(p);if(q>=0)fA(q);if(r>=0)fT(r);if(z>=0)fT(z);};
   ap();double ns;int e=val(ns);if(m==0)e=-99;
   if(m>0&&(ns>=cur||U()<exp((ns-cur)/tp))){cur=ns;if(e>best){best=e;bA=A;bT=T;}}else ap();}
  hist[best]++;
  if(best>gbest||best>=thr){gbest=max(gbest,best);printf("D=%d N=%d val=%d (counterexample at %d)\n A ",D,N,best,thr);for(char x:bA)putchar(x?'1':'.');printf("\n T ");for(char x:bT)putchar(x?'1':'.');
   printf("\n B ");for(int b=-N;b<=2*N;b++){int mm=0;for(int a=0;a<N;a++)if(bA.size()&&bA[a]&&!(a+b>=0&&a+b<M&&bT[a+b]))mm++;putchar(mm<=D?'1':'.');}puts("");fflush(stdout);if(best>=thr){return 0;}}
 }
 printf("D=%d hist:",D);for(auto&x:hist)printf(" %d:%d",x.first,x.second);puts("");}
