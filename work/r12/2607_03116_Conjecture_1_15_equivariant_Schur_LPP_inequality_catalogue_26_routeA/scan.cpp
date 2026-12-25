// usage: scan k n mode ; partitions in k x (n-k). structure constants of factorial Schur in H_T(Gr(k,n)), alpha specialised.
#include <bits/stdc++.h>
using namespace std;
#ifndef W
#define W 4
#endif
typedef unsigned __int128 u128; typedef uint64_t u64;
struct U{ u64 d[W]; U(u64 x=0){d[0]=x;for(int i=1;i<W;i++)d[i]=0;}
 explicit operator bool()const{for(int i=0;i<W;i++)if(d[i])return true;return false;}
 bool operator!()const{return !bool(*this);}
 U& operator+=(const U&o){u64 c=0;for(int i=0;i<W;i++){u128 t=(u128)d[i]+o.d[i]+c;d[i]=(u64)t;c=(u64)(t>>64);}return *this;}
 U operator-()const{U r;for(int i=0;i<W;i++)r.d[i]=~d[i];r+=U(1);return r;}
 U& operator-=(const U&o){return *this+=-o;}
 friend U operator+(U a,const U&b){return a+=b;} friend U operator-(U a,const U&b){return a-=b;}
 friend U operator*(const U&a,const U&b){U r;for(int i=0;i<W;i++)if(a.d[i]){u64 c=0;for(int j=0;i+j<W;j++){u128 t=(u128)a.d[i]*b.d[j]+r.d[i+j]+c;r.d[i+j]=(u64)t;c=(u64)(t>>64);}}return r;}
 U& operator*=(const U&o){return *this=*this*o;}
 friend U operator<<(U a,int s){U r;int w=s/64,b=s%64;for(int i=W-1;i>=w;i--){r.d[i]=a.d[i-w]<<b;if(b&&i-w-1>=0)r.d[i]|=a.d[i-w-1]>>(64-b);}return r;}
 U sar(int b)const{U r;for(int i=0;i<W;i++){r.d[i]=d[i]>>b;if(i+1<W)r.d[i]|=d[i+1]<<(64-b);else r.d[i]=(u64)((int64_t)d[i]>>b);}return r;} };
int k,n,m; vector<vector<int>> P; map<vector<int>,int> id; vector<int> sz; int N;
vector<U> C; // C[mu][lam][nu]
inline U& c(int a,int b,int v){return C[((size_t)a*N+b)*N+v];}
void gen(vector<int>&p,int mx){ if((int)p.size()==k){P.push_back(p);return;} for(int a=0;a<=mx;a++){p.push_back(a);gen(p,a);p.pop_back();}}
int BITS=24;
void build(const vector<U>&y){ // y[1..n]
  // e_r(X) on wedge
  vector<vector<vector<pair<int,U>>>> e(k+1,vector<vector<pair<int,U>>>(N));
  for(int l=0;l<N;l++){ vector<map<int,U>> acc(k+1);
    for(int S=0;S<(1<<k);S++) for(int A=S;;A=(A-1)&S){ // A incremented
      U w=1; vector<int> q=P[l]; bool ok=true;
      for(int i=0;i<k;i++) if(S>>i&1){ if(A>>i&1) q[i]++; else w*=y[P[l][i]+k-i]; } // b=lam_i+k-1-i, y_{b+1}
      for(int i=0;i<k&&ok;i++){ if(q[i]>m) ok=false; if(i&&q[i]>q[i-1]) ok=false; }
      if(ok) acc[__builtin_popcount(S)][id[q]]+=w;
      if(!A)break; }
    for(int r=0;r<=k;r++) for(auto&x:acc[r]) e[r][l].push_back(x); }
  // factorial e
  vector<vector<vector<pair<int,U>>>> E(k+1,vector<vector<pair<int,U>>>(N));
  for(int r=1;r<=k;r++){ vector<U> h(r+1,0); h[0]=1; for(int v=1;v<=k-r+1;v++) for(int j=1;j<=r;j++) h[j]+=y[v]*h[j-1];
    for(int l=0;l<N;l++){ map<int,U> a; for(int j=0;j<=r;j++) for(auto&x:e[r-j][l]) a[x.first]+=(j&1?-(h[j]*x.second):h[j]*x.second);
      for(auto&x:a) if(x.second) E[r][l].push_back(x);} }
  fill(C.begin(),C.end(),0);
  vector<int> ord(N); iota(ord.begin(),ord.end(),0);
  auto col=[&](int a){int r=0; while(r<k&&P[a][r])r++; return r;};
  sort(ord.begin(),ord.end(),[&](int a,int b){ if(sz[a]!=sz[b]) return sz[a]<sz[b]; return col(a)>col(b);});
  for(int mu:ord){ if(!sz[mu]){ for(int l=0;l<N;l++) c(mu,l,l)=1; continue;}
    int r=col(mu); vector<int> b=P[mu]; for(int i=0;i<r;i++) b[i]--; int be=id[b];
    #pragma omp parallel for
    for(int l=0;l<N;l++){ U*row=&c(mu,l,0); U*br=&c(be,l,0);
      for(int q=0;q<N;q++) if(br[q]) for(auto&x:E[r][q]) row[x.first]+=br[q]*x.second;
      for(auto&x:E[r][be]) if(x.first!=mu){ U*o=&c(x.first,l,0); for(int v=0;v<N;v++) row[v]-=x.second*o[v]; } } }
}
string str(int a){string s="(";for(int i=0;i<k;i++)s+=to_string(P[a][i])+(i<k-1?",":")");return s;}
long check(const vector<int>&ex){ // ex exponents, -1 = zero; decode packed base 2^BITS
  long bad=0; static long shown=0;
  #pragma omp parallel for schedule(dynamic) reduction(+:bad)
  for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){ vector<int> j(k),t(k); bool n1=true,n2=true;
    for(int i=0;i<k;i++){ j[i]=max(P[a][i],P[b][i]); t[i]=min(P[a][i],P[b][i]); if(P[a][i]>P[b][i])n1=false; if(P[a][i]<P[b][i]) n2=false;}
    if(n1||n2) continue; int J=id[j],T=id[t];
    for(int v=0;v<N;v++){ U s=c(T,J,v)-c(a,b,v); if(!s) continue;
      bool neg=false,big=false; int pos=0; string tr;
      while(s && pos<=(64*W)/BITS){ int64_t lo=(int64_t)(s.d[0]&((1ULL<<BITS)-1)); if(lo>>(BITS-1)) lo-=(int64_t)1<<BITS; if(lo<0) neg=true; if(llabs(lo)>>(BITS-3)) big=true; tr+=to_string((long)lo)+" "; s=(s-(lo<0?-U(-lo):U(lo))).sar(BITS); pos++; }
      if(big||pos>(2*(sz[a]+sz[b]-sz[v])+1)||pos>=(64*W)/BITS){
        #pragma omp critical
        if(shown++<20){printf("OVERFLOW %s\n",tr.c_str());} }
      if(neg){ bad++;
        #pragma omp critical
        if(shown++<20){ printf("NEG k=%d n=%d alpha-exps:",k,n); for(int x:ex)printf(" %d",x); printf(" lam=%s mu=%s nu=%s deg=%d coefs[%s]\n",str(a).c_str(),str(b).c_str(),str(v).c_str(),sz[a]+sz[b]-sz[v],tr.c_str()); fflush(stdout);} } } }
  return bad; }

// Temperley-Lieb refinement: s_l s_m = sum over noncrossing matchings tau compatible with (l,m) of F_{tau,D}.
bool TL=false; long tlchecks=0,tlbad=0,tlincons=0,tlcoef=0;
void match(const vector<int>&A,vector<int>&st,vector<int>&pr,int i,vector<vector<int>>&out){ int r=A.size(); if(i==r){ if(st.empty()) out.push_back(pr); return;}
  if((int)st.size()<r-i){ st.push_back(i); match(A,st,pr,i+1,out); st.pop_back(); }
  if(!st.empty()){ int j=st.back(); st.pop_back(); pr[i]=j;pr[j]=i; match(A,st,pr,i+1,out); st.push_back(j);} }
void tl(){ map<int,int> J; auto mask=[&](int a){int z=0;for(int i=0;i<k;i++) z|=1<<(P[a][i]+k-1-i);return z;};
  for(int a=0;a<N;a++) J[mask(a)]=a;
  map<pair<int,int>,vector<pair<int,int>>> cl; for(auto&x:J)for(auto&z:J) if(x.first<=z.first) cl[{x.first^z.first,x.first&z.first}].push_back({x.first,z.first});
  for(auto&q:cl){ int S=q.first.first,I0=q.first.second; vector<int>A;for(int i=0;i<n;i++)if(S>>i&1)A.push_back(i); int r=A.size();
    vector<vector<int>> M; vector<int>st,pr(r); match(A,st,pr,0,M); 
    auto area=[&](const vector<int>&p){long z=0;for(int i=0;i<r;i++)z+=p[i]>i?p[i]-i:0;return z;}; // sum of arc lengths = area under Dyck path
    sort(M.begin(),M.end(),[&](const vector<int>&a,const vector<int>&b){return area(a)>area(b);});
    auto comp=[&](const vector<int>&p,int x){for(int i=0;i<r;i++) if(((x>>A[i])&1)==((x>>A[p[i]])&1)) return false; return true;};
    vector<vector<U>> F(M.size());
    for(size_t t=0;t<M.size();t++){ int x=I0,z=I0; for(int i=0;i<r;i++) (M[t][i]>i?x:z)|=1<<A[i]; F[t].resize(N); int a=J[x],b=J[z];
      for(int v=0;v<N;v++)F[t][v]=c(a,b,v); for(size_t u=0;u<M.size();u++) if(u!=t&&comp(M[u],x)){ if(u>t){puts("ORDER");exit(1);} for(int v=0;v<N;v++)F[t][v]-=F[u][v]; }
      for(int v=0;v<N;v++) if(F[t][v]){ tlcoef++; U s=F[t][v]; int pos=0; while(s&&pos<=(64*W)/BITS){ int64_t lo=(int64_t)(s.d[0]&((1ULL<<BITS)-1)); if(lo>>(BITS-1))lo-=(int64_t)1<<BITS; if(lo<0||llabs(lo)>>(BITS-3)){tlbad++; if(tlbad<10)printf("TLBAD S=%d I0=%d nu=%s coef %ld\n",S,I0,str(v).c_str(),(long)lo);} s=(s-(lo<0?-U(-lo):U(lo))).sar(BITS);pos++; } } }
    for(auto&w:q.second){ tlchecks++; int a=J[w.first],b=J[w.second]; for(int v=0;v<N;v++){ U s=c(a,b,v); for(size_t u=0;u<M.size();u++) if(comp(M[u],w.first)) s-=F[u][v]; if(s){tlincons++;break;} } } } }
int main(int c_,char**v){ k=atoi(v[1]);n=atoi(v[2]);m=n-k; int mode=atoi(v[3]); int R=c_>4?atoi(v[4]):0; if(c_>5) BITS=atoi(v[5]); TL=c_>6;
  vector<int>p;gen(p,m);N=P.size(); for(int i=0;i<N;i++){id[P[i]]=i;sz.push_back(accumulate(P[i].begin(),P[i].end(),0));}
  C.assign((size_t)N*N*N,0); long tot=0,runs=0;
  auto run=[&](vector<int> ex){ vector<U> y(n+2,0); for(int i=1;i<n+1;i++) y[i+1]=y[i]+((i<n&&ex[i-1]>=0)?(U)1<<(BITS*ex[i-1]):(U)0); build(y); tot+=check(ex); if(TL) tl(); runs++; };
  if(mode==1){ BITS=40; for(int a=0;a<n-1;a++){ vector<int> ex(n-1,-1); ex[a]=0; run(ex);} }
  if(mode==2){ for(int a=0;a<n-1;a++)for(int b=a+1;b<n-1;b++){ vector<int> ex(n-1,-1); ex[a]=0;ex[b]=1; run(ex);} }
  if(mode==3){ mt19937 g(R+1); for(int t=0;t<R;t++){ vector<int> ex(n-1); for(auto&x:ex) x=int(g()%3)-1; run(ex);} }
  if(TL) printf("TL: products checked %ld inconsistent %ld ; nonzero coefficients of F %ld negative %ld\n",tlchecks,tlincons,tlcoef,tlbad);
  if(mode==0){ // print constants for self-test
    vector<int> ex(n-1,0); BITS=40; run(ex); for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int w=0;w<N;w++) if(c(a,b,w)) printf("%s %s %s %ld\n",str(a).c_str(),str(b).c_str(),str(w).c_str(),(long)c(a,b,w).d[0]); }
  printf("k=%d n=%d N=%d mode=%d runs=%ld negatives=%ld\n",k,n,N,mode,runs,tot); }
