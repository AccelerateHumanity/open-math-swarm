// Exact test "Adam wins the acyclic game with <=m memory states" + annealing search for games needing more.
// State at a vertex = family of visited colour sets (down-closed, bitmask over subsets).
#include <bits/stdc++.h>
using namespace std; typedef uint32_t F; typedef mt19937_64 R;
int K,M=2; int FULL;
struct G{int n; vector<int> own,col; vector<uint32_t> e;};
F addc[6][32]; F downs[32];
F plusc(F f,int c){ if(!c) return f; F r=0; for(F g=f;g;g&=g-1) r|=downs[__builtin_ctz(g)|(1<<(c-1))]; return r;}
struct Sol{ const G&g; vector<unordered_map<F,char>> memo; long nodes=0; 
 Sol(const G&g):g(g),memo(g.n){}
 bool J(int u,F f){ auto it=memo[u].find(f); if(it!=memo[u].end()) return it->second;
  F h=plusc(f,g.col[u]); bool r; if(h>>FULL&1) r=false; else if(!g.e[u]) r=true; else if(g.own[u]==0){ r=true; for(uint32_t s=g.e[u];s&&r;s&=s-1) r=J(__builtin_ctz(s),h);} else { r=false; for(uint32_t s=g.e[u];s&&!r;s&=s-1) r=J(__builtin_ctz(s),h);} 
  return memo[u][f]=r;}
 static void reduce(vector<F>&v){ vector<F> o; sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end()); for(F a:v){bool d=false; for(F b:v) if(a!=b&&(a&b)==a) d=true; if(!d)o.push_back(a);} v=o;}
 // exact search
 bool ex(int u, vector<vector<F>>&inc,long lim){ if(++nodes>lim) throw 1; if(u==g.n) return true;
  vector<F> v=inc[u]; reduce(v); if(v.empty()) return ex(u+1,inc,lim);
  vector<F> grp; return part(u,v,0,grp,inc,lim);}
 bool part(int u,vector<F>&v,size_t i,vector<F>&grp,vector<vector<F>>&inc,long lim){
  if((int)v.size()<=M) return mv(u,v,0,inc,lim);
  if(i==v.size()) return mv(u,grp,0,inc,lim);
  for(size_t q=0;q<grp.size();q++){ F o=grp[q]; if(J(u,o|v[i])){grp[q]|=v[i]; if(part(u,v,i+1,grp,inc,lim)) return true; grp[q]=o;}}
  if((int)grp.size()<M){grp.push_back(v[i]); if(part(u,v,i+1,grp,inc,lim)) return true; grp.pop_back();}
  return false;}
 bool mv(int u,vector<F> grp,size_t i,vector<vector<F>>&inc,long lim){
  if(i==grp.size()) return ex(u+1,inc,lim); F h=plusc(grp[i],g.col[u]);
  if(!g.e[u]) return mv(u,grp,i+1,inc,lim);
  if(g.own[u]==0){ for(uint32_t s=g.e[u];s;s&=s-1) inc[__builtin_ctz(s)].push_back(h); bool r=mv(u,grp,i+1,inc,lim); for(uint32_t s=g.e[u];s;s&=s-1) inc[__builtin_ctz(s)].pop_back(); return r;}
  for(uint32_t s=g.e[u];s;s&=s-1){int w=__builtin_ctz(s); if(!J(w,h)) continue; inc[w].push_back(h); bool r=mv(u,grp,i+1,inc,lim); inc[w].pop_back(); if(r) return true;}
  return false;}
 // random rollout
 bool roll(R&r){ vector<vector<F>> inc(g.n); inc[0].push_back(1);
  for(int u=0;u<g.n;u++){ vector<F> v=inc[u]; reduce(v); if(v.empty()) continue; 
   if((int)v.size()>M){ shuffle(v.begin(),v.end(),r); vector<F> grp; for(F a:v){ vector<int> o; for(int q=0;q<(int)grp.size();q++) if(J(u,grp[q]|a)) o.push_back(q); if((int)grp.size()<M){o.push_back(-1);} if(o.empty()) return false; int c=o[r()%o.size()]; if(c<0)grp.push_back(a); else grp[c]|=a;} v=grp;}
   for(F a:v){ F h=plusc(a,g.col[u]); if(!g.e[u]) continue; vector<int> o; for(uint32_t s=g.e[u];s;s&=s-1){int w=__builtin_ctz(s); if(g.own[u]==0) inc[w].push_back(h); else if(J(w,h)) o.push_back(w);} if(g.own[u]==1) inc[o[r()%o.size()]].push_back(h);} }
  return true;}
};
double score(const G&g,R&r,int T=60){ Sol s(g); if(!s.J(0,1)) return 2; int ok=0; for(int i=0;i<T;i++) ok+=s.roll(r); return ok/(double)T;}
bool need_more(const G&g){ Sol s(g); if(!s.J(0,1)) return false; vector<vector<F>> inc(g.n); inc[0].push_back(1); try{ return !s.ex(0,inc,3000000);}catch(int){ return false;} }
void pr(const G&g){ for(int u=0;u<g.n;u++){ printf("%d:%c%d[",u,"EA"[g.own[u]],g.col[u]); for(uint32_t s=g.e[u];s;s&=s-1) printf("%d ",__builtin_ctz(s)); printf("] ");} puts("");fflush(stdout);}

// make Eve's edges maximal and Adam's edges minimal, keeping Adam winning (memory need is monotone in both)
bool wins(const G&g){ Sol s(g); return s.J(0,1);}
int N2; 
void saturate(G&g,R&r){ vector<array<int,2>> L; for(int a=0;a<g.n;a++) for(int b=a+1;b<g.n;b++) L.push_back({a,b}); shuffle(L.begin(),L.end(),r);
 for(auto&p:L){int a=p[0]; uint32_t bit=1u<<p[1]; if(g.own[a]==0&&!(g.e[a]&bit)&&g.e[a]!=0){ g.e[a]|=bit; if(!wins(g)) g.e[a]&=~bit; } else if(g.own[a]==1&&(g.e[a]&bit)&&__builtin_popcount(g.e[a])>1){ g.e[a]&=~bit; if(!wins(g)) g.e[a]|=bit; } } }
int main(int c,char**v){ K=atoi(v[1]); int n=atoi(v[2]); double tl=atof(v[3]); R r(atoi(v[4])); int want=c>5?atoi(v[5]):3; FULL=(1<<K)-1;
 for(int s=0;s<=FULL;s++){downs[s]=0; for(int t=0;t<=FULL;t++) if((t&s)==t) downs[s]|=1u<<t;}
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long it=0,runs=0,ex=0; int found=0; map<int,int> hist;
 while(el()<tl&&found<want){ runs++; G g; g.n=n; g.own.assign(n,0); g.col.assign(n,0); g.e.assign(n,0);
  do{ vector<int> cs; for(int i=1;i<=K;i++){cs.push_back(i);cs.push_back(i);} while((int)cs.size()<n-1) cs.push_back(0); shuffle(cs.begin(),cs.end(),r);
  for(int i=1;i<n;i++) g.col[i]=cs[i-1]; for(int i=0;i<n;i++) g.own[i]=(g.col[i]==0&&i)?1:0;
  for(int i=0;i<n;i++){ g.e[i]=0; for(int j=i+1;j<n;j++) if(r()%(g.own[i]?2:6)==0) g.e[i]|=1u<<j;} }while(!wins(g));
  saturate(g,r); double cur=score(g,r,40),best=cur; int stale=0;
  while(stale<1500&&el()<tl){ it++; G h=g; int k=1+r()%3; while(k--){ int a=r()%n,b=r()%n; int o=r()%10; if(a>b)swap(a,b); if(o<6){ if(a<b) h.e[a]^=1u<<b;} else if(o<7){ if(a&&!h.col[a]) h.own[a]^=1;} else if(o<9){ if(a&&b){ swap(h.col[a],h.col[b]); swap(h.own[a],h.own[b]); }} else if(a&&a+1<n){int x=a,y=a+1; h.e[x]&=~(1u<<y); swap(h.own[x],h.own[y]);swap(h.col[x],h.col[y]);swap(h.e[x],h.e[y]); for(int q=0;q<x;q++){int p1=h.e[q]>>x&1,p2=h.e[q]>>y&1; h.e[q]&=~((1u<<x)|(1u<<y)); h.e[q]|=(uint32_t)p1<<y|(uint32_t)p2<<x;}} }
   if(!wins(h)){stale++;continue;} saturate(h,r); double s=score(h,r,40); if(s<=cur||exp((cur-s)/0.03)>(r()%1000000)/1e6){ g=h; cur=s;} if(cur<best){best=cur;stale=0;} else stale++;
   if(s<=0.05){ ex++; if(need_more(h)){found++; printf("FOUND k=%d n=%d t=%.0f ",K,n,el()); pr(h); break;} } }
  hist[(int)(best*10)]++; }
 printf("k=%d n=%d runs=%ld iters=%ld exact=%ld found=%d best-hist:",K,n,runs,it,ex,found); for(auto&p:hist) printf(" %.1f:%d",p.first/10.0,p.second); puts(""); }
