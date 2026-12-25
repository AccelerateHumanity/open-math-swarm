// Simulated annealing for violations of s_{n-h}(T) >= C(n-d+1,h). Usage: anneal N D seconds seed
// Target exponent h is chosen per run; T restricted to diameter exactly D. Starts: random blow-ups of a D-path, matching families.
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;
int n;U o[20],in_[20];vector<char> f;
int diam(){U F=(1u<<n)-1;int d=0;for(int i=0;i<n;i++){U S=1u<<i,fr=S;int k=0;while(S!=F){U g=0;for(U t=fr;t;t&=t-1)g|=o[__builtin_ctz(t)];fr=g&~S;if(!fr)return 99;S|=fr;k++;}d=max(d,k);}return d;}
void counts(vector<int>&s){fill(s.begin(),s.end(),0);U F=(1u<<n)-1;for(U S=1;S<=F;S++){int p=__builtin_popcount(S);char r=0;
  if(p==3){r=1;for(U t=S;t;t&=t-1)if(__builtin_popcount(o[__builtin_ctz(t)]&S)!=1){r=0;break;}}
  else if(p>3)for(U t=S;t;t&=t-1){int w=__builtin_ctz(t);if(f[S^(1u<<w)]&&(o[w]&S)&&(in_[w]&S)){r=1;break;}}
  f[S]=r;s[p]+=r;}}
void flip(int i,int j){U a=1u<<i,b=1u<<j;if(o[i]&b){o[i]^=b;in_[j]^=a;o[j]^=a;in_[i]^=b;}else{o[j]^=a;in_[i]^=b;o[i]^=b;in_[j]^=a;}}
int main(int c,char**v){n=atoi(v[1]);int D=atoi(v[2]);double T=atof(v[3]);mt19937 g(atoi(v[4]));f.resize(1<<n);vector<double> C(n+1);int m=n-D+1;C[0]=1;for(int i=1;i<=m;i++)C[i]=C[i-1]*(m-i+1)/i;
 vector<int> s(n+1);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<double> best(m+1,1e9);int runs=0;long long ev=0;double U01=0;auto rnd=[&]{return g()/4294967296.0;};
 while(el()<T){int h=m/2;if(g()%3==0)h=2+g()%max(1,m/2-1);if(g()%4==0&&n-(m/2+1)>=3)h=m/2+1;
  do{ // levels
   vector<int> L(n);for(int i=0;i<n;i++)L[i]=i<=D?i:g()%(D+1);memset(o,0,sizeof o);memset(in_,0,sizeof in_);double q=rnd();
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int a=i,b=j;if(L[a]>L[b])swap(a,b);bool e;if(L[a]==L[b])e=g()&1;else if(L[b]==L[a]+1)e=(a<=D&&b<=D)||rnd()<q;else e=0;if(!e)swap(a,b);o[a]|=1u<<b;in_[b]|=1u<<a;}
  }while(diam()!=D);
  counts(s);ev++;double cur=s[n-h]/C[h];double run=2000*(n<=13?2:1);double T0=.05;double rb=cur;
  for(int it=0;it<run&&el()<T;it++){double te=T0*pow(.01,it/run);int k=1+g()%3;int P[3][2];for(int a=0;a<k;a++){int i=g()%n,j;do j=g()%n;while(j==i);P[a][0]=i;P[a][1]=j;flip(i,j);}
   bool ok=diam()==D;double nw=0;if(ok){counts(s);ev++;nw=s[n-h]/C[h];
     for(int x=1;2*x<=m;x++)if(s[n-x]<C[x]-.5){printf("VIOLATION n=%d D=%d h=%d s=%d C=%g o:",n,D,x,s[n-x],C[x]);for(int i=0;i<n;i++)printf(" %x",o[i]);puts("");fflush(stdout);return 0;}
     for(int x=1;x<=m&&n-x>=3;x++)best[x]=min(best[x],s[n-x]/C[x]);}
   if(ok&&(nw<=cur||rnd()<exp((cur-nw)/te)))cur=nw;else for(int a=k-1;a>=0;a--)flip(P[a][0],P[a][1]);}
  runs++;}
 printf("n=%d D=%d runs=%d evals=%lld best ratio by h:",n,D,runs,ev);for(int x=1;x<=m&&n-x>=3;x++)printf(" %d:%.4f",x,best[x]);puts("");}
