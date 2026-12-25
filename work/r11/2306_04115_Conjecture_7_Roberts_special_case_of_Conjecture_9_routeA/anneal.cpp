// anneal: minimise |<G>| - U_k(|G|) over families G of k-subsets of [v]  (Conjecture 9; N=C(t,k) gives Conjecture 7)
// usage: anneal k v N seconds seed   (N=0: N chosen at random for each restart)
#include <bits/stdc++.h>
using namespace std; typedef uint16_t u16; typedef mt19937_64 R;
int k,v; vector<u16> buf;
int closure(const vector<int>&G,int v){int n=1<<v; fill(buf.begin(),buf.begin()+n,0); for(int g:G)buf[g]=g;
 for(int i=0;i<v;i++){int h=1<<i; if(h>=16){for(int b=0;b<n;b+=2*h){u16*p=&buf[b],*q=p+h;for(int j=0;j<h;j++)q[j]|=p[j];}}
  else for(int b=0;b<n;b+=2*h)for(int j=0;j<h;j++)buf[b+h+j]|=buf[b+j];}
 int c=0; for(int i=1;i<n;i++)c+=buf[i]==i; return c;}
int main(int a,char**b){k=atoi(b[1]);v=atoi(b[2]);int N0=atoi(b[3]);double T=atof(b[4]);R r(atoi(b[5]));buf.resize(1<<16);
 vector<int> S; for(int i=1;i<1<<v;i++)if(__builtin_popcount(i)==k)S.push_back(i);
 // max-lex: larger max later; same max: min of symmetric difference in A => A first
 auto ord=S; sort(ord.begin(),ord.end(),[](int x,int y){int hx=31-__builtin_clz(x),hy=31-__builtin_clz(y); if(hx!=hy)return hx<hy; int d=x^y; return d&&(x&(d&-d));});
 int B=S.size(); vector<int> U(B+1); for(int N=1;N<=B;N++){ if(N0&&N!=N0)continue; vector<int>G(ord.begin(),ord.begin()+N);U[N]=closure(G,v);}
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int best=1e9; map<int,int> hist; long ev=0; uniform_real_distribution<double> u(0,1);
 while(el()<T){ int N=N0?N0:1+r()%B; if(N>B){puts("N too big");return 0;} auto P=S; 
  int st=r()%3; if(st==0)shuffle(P.begin(),P.end(),r); else { // biased starts: weights on points
   vector<double>w(v);for(auto&x:w)x=pow(u(r),st*2.0);vector<pair<double,int>>q;for(int s:P){double z=0;for(int i=0;i<v;i++)if(s>>i&1)z+=w[i];q.push_back({-z-0.3*u(r),s});}sort(q.begin(),q.end());for(int i=0;i<B;i++)P[i]=q[i].second;}
  vector<int>G(P.begin(),P.begin()+N),H(P.begin()+N,P.end()); int E=closure(G,v); int ste=20000; double T0=2+E*0.02; int lb=E;vector<int> bg=G;
  // force full support counted separately: only report families using all v points
  for(int s=0;s<ste&&!H.empty();s++){ if(s%256==0&&el()>T)break; double te=T0*pow(0.1/T0,(double)s/ste); int i=r()%N,j=r()%H.size();
    if(r()%2){ // guided: replacement contained mostly in unions - prefer neighbour swap
      for(int q=0;q<20&&__builtin_popcount(H[j]^G[r()%N])>2;q++)j=r()%H.size();}
    swap(G[i],H[j]); int su=0;for(int g:G)su|=g; int F=su==(1<<v)-1?closure(G,v):1<<20; ev++; if(F<=E||u(r)<exp((E-F)/te)){E=F;if(E<lb){lb=E;bg=G;}}else swap(G[i],H[j]);}
  int d=lb-U[N]; hist[d]++; if(d<best){best=d;} if(d<0){printf("VIOLATION k=%d v=%d N=%d closure=%d U=%d :",k,v,N,lb,U[N]);for(int g:bg)printf(" %d",g);puts("");fflush(stdout);}
 }
 printf("k=%d v=%d N=%d U=%d evals=%ld best diff=%d hist:",k,v,N0,N0?U[N0]:0,ev,best);int c=0;for(auto&p:hist)if(c++<8)printf(" %d:%d",p.first,p.second);puts("");}
