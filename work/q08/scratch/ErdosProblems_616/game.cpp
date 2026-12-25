// Adversary game for t(R) >= K+1 ?  Hypothetical R-uniform H, no K-set is a transversal,
// every non-concurrent subfamily spans >= 3R-2 vertices.
// State = Venn diagram sizes of the edges found so far. Move: pick K-set T (cell counts); H must
// contain an edge h missing T. Enumerate ALL possible Venn traces of h. Refuted if every branch dies.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> S; // size[mask], index 0 unused
int R,K,NEED,MAXM,P; long long nodes=0; int maxdepth=0; double tlimit; 
chrono::steady_clock::time_point t0;
static bool timeup(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tlimit;}
struct Enum{ // enumerate responses
  int m; const S&s; const S&T; long long cap; vector<S>*out; long long cnt=0;
  vector<int> cells; vector<int> ub; 
  vector<int> x; // per mask
  struct Up{int mask;int lim;}; vector<Up> ups; // |h ∩ U_S| <= lim
  vector<vector<int>> sufE; vector<int> eSum; vector<int> upSum; int tot=0; vector<int> inter,uni;
  long long steps=0; bool over=false;
  Enum(int m,const S&s,const S&T,long long cap,vector<S>*o):m(m),s(s),T(T),cap(cap),out(o){}
  bool run(){
    int F=1<<m; inter.assign(F,0);uni.assign(F,0); vector<int> interT(F,0);
    for(int A=1;A<F;A++)for(int c=1;c<F;c++){ if((c&A)==A){inter[A]+=s[c];interT[A]+=s[c]-T[c];} if(c&A)uni[A]+=s[c];}
    for(int A=1;A<F;A++) if(interT[A]==0){int l=uni[A]+R-NEED; if(l<0)return true; ups.push_back({A,l});}
    for(int c=1;c<F;c++) if(s[c]-T[c]>0)cells.push_back(c);
    sort(cells.begin(),cells.end(),[&](int a,int b){int p=__builtin_popcount(a),q=__builtin_popcount(b);return p!=q?p>q:a<b;});
    sufE.assign(cells.size()+1,vector<int>(m,0));
    for(int i=(int)cells.size()-1;i>=0;i--){sufE[i]=sufE[i+1];for(int e=0;e<m;e++)if(cells[i]>>e&1)sufE[i][e]+=s[cells[i]]-T[cells[i]];}
    eSum.assign(m,0);upSum.assign(ups.size(),0);x.assign(F,0);
    rec(0); return !over;
  }
  void rec(size_t i){
    if(over)return; if(++steps>20000000){over=true;return;}
    for(int e=0;e<m;e++) if(eSum[e]+sufE[i][e]<P)return;
    if(i==cells.size()){ leaf();return;}
    int c=cells[i],mx=min(s[c]-T[c],R-tot);
    for(size_t j=0;j<ups.size();j++) if(ups[j].mask&c)mx=min(mx,ups[j].lim-upSum[j]);
    for(int v=mx;v>=0&&!over;v--){
      x[c]=v;tot+=v;for(int e=0;e<m;e++)if(c>>e&1)eSum[e]+=v;for(size_t j=0;j<ups.size();j++)if(ups[j].mask&c)upSum[j]+=v;
      rec(i+1);
      tot-=v;for(int e=0;e<m;e++)if(c>>e&1)eSum[e]-=v;for(size_t j=0;j<ups.size();j++)if(ups[j].mask&c)upSum[j]-=v;
    } x[c]=0;
  }
  void leaf(){
    int F=1<<m; 
    for(int A=1;A<F;A++){int in=0,un=0;for(int c:cells){if((c&A)==A)in+=x[c];if(c&A)un+=x[c];}
      if(in==0&&uni[A]+R-un<NEED)return;
      if(__builtin_popcount(A)==2&&in==0)return;
    }
    cnt++; if(out){S n(2*F,0);for(int c=1;c<F;c++){n[c]=s[c]-x[c];n[c|F]=x[c];}n[F]=R-tot;out->push_back(n);}
    if(cnt>=cap)over=true;
  }
};
S canon(const S&s,int m){ vector<int>p(m);iota(p.begin(),p.end(),0);S best;int F=1<<m;
  if(m>7)return s; S t(F);
  do{ for(int c=1;c<F;c++){int d=0;for(int e=0;e<m;e++)if(c>>e&1)d|=1<<p[e];t[d]=s[c];} if(best.empty()||t<best)best=t;}while(next_permutation(p.begin(),p.end()));return best;}
map<S,bool> memo; long long seen=0;
mt19937 rng(1);
int NC=400;
// returns true if refuted
bool solve(const S&s,int m,int depthLeft,vector<string>*log){
  nodes++; maxdepth=max(maxdepth,m); if(timeup())return false;
  S cs=canon(s,m); auto it=memo.find(cs); if(it!=memo.end()&&it->second)return true;
  int F=1<<m; 
  // candidate T
  set<S> cand; vector<int> inter(F,0); for(int A=1;A<F;A++)for(int c=1;c<F;c++)if((c&A)==A)inter[A]+=s[c];
  // structured: T contains full ∩A (size<=K), completed; or K points from ∩A
  vector<int> cells;for(int c=1;c<F;c++)if(s[c]>0&&__builtin_popcount(c)>=2)cells.push_back(c);
  auto rnd=[&](S T,int left,int A){ // fill from cells within ∩A preferably
    for(int tr=0;tr<200&&left;tr++){ int c=cells[rng()%cells.size()]; if(A&&tr<100&&(c&A)!=A)continue; if(T[c]<s[c]){T[c]++;left--;} } if(!left)cand.insert(T);};
  for(int rep=0;rep<4000&&(int)cand.size()<NC;rep++){ int A=1+rng()%(F-1); if(__builtin_popcount(A)<2)continue; int B=1+rng()%(F-1); if(__builtin_popcount(B)<2)B=A;
    S T(F,0);int left=K; if(inter[A]<=K){for(int c=1;c<F;c++)if((c&A)==A){T[c]=s[c];left-=s[c];}}
    int need=0;for(int c=1;c<F;c++)if((c&B)==B)need+=s[c]-T[c];
    if(need<=left&&rng()%3){for(int c=1;c<F;c++)if((c&B)==B){left-=s[c]-T[c];T[c]=s[c];}}
    rnd(T,left,inter[A]<=K?B:A);
  }
  long long best=1000000; S bT;
  for(auto&T:cand){ if(timeup())return false; Enum e(m,s,T,best,nullptr); bool ok=e.run(); if(ok&&e.cnt<best){best=e.cnt;bT=T;if(!best)break;} }
  if(bT.empty())return false;
  if(best==0){memo[cs]=true;return true;}
  if(m>=MAXM)return false;
  vector<S> ch; Enum e(m,s,bT,1e9,&ch); e.run();
  set<S> uq; for(auto&c:ch)uq.insert(canon(c,m+1));
  if(m<=4){printf("%*sm=%d responses=%lld uniq=%zu T:",m,"",m,best,uq.size());for(int c=1;c<F;c++)if(bT[c])printf(" %d^%d",c,bT[c]);printf("  t=%.0f\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);}
  for(auto&c:uq) if(!solve(c,m+1,depthLeft-1,log)){ if(m<=4||1){ static int sh=0; if(sh++<6){printf("OPEN m=%d:",m+1);for(size_t q=1;q<c.size();q++)if(c[q])printf(" %zu:%d",q,c[q]);puts("");fflush(stdout);} } return false;}
  memo[cs]=true; return true;
}
int main(int c,char**v){R=atoi(v[1]);K=atoi(v[2]);MAXM=atoi(v[3]);tlimit=atof(v[4]);if(c>5)NC=atoi(v[5]);NEED=3*R-2;t0=chrono::steady_clock::now();
  bool all=true;
  // e,f = pair of minimum intersection a (a>=K+1); all a < R
  for(int a=R-1;a>=K+1;a--){ P=a; memo.clear(); S s(4,0); s[3]=a;s[1]=s[2]=R-a; bool r=solve(s,2,MAXM,nullptr); printf("a=%d refuted=%d nodes=%lld maxm=%d\n",a,r,nodes,maxdepth);fflush(stdout); if(!r)all=false; }
  printf("R=%d K=%d ALL REFUTED=%d\n",R,K,all);
}
