// Random + hill-climbing search for coordinate log-concavity failures of type A_n cluster monomials.
// usage: search n seconds seed maxexp maxdeg
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef unsigned long long u64;
typedef vector<pair<u64,u128>> Poly; // key: 8 bits per variable, offset handled by adding (bias 0 per factor, tracked mod 256)
int n,N; mt19937_64 rng;
bool cross(int a,int b,int c,int d){ if(a>b)swap(a,b); if(c>d)swap(c,d); if(a==c||a==d||b==c||b==d) return false; bool x=a<c&&c<b,y=a<d&&d<b; return x!=y;}
typedef vector<pair<int,int>> Tri;
void rt(int i,int j,Tri&t){ if(j-i<2)return; int k=i+1+rng()%(j-i-1); if(k-i>1)t.push_back({i,k}); if(j-k>1)t.push_back({k,j}); rt(i,k,t); rt(k,j,t);} 
u64 addk(u64 a,u64 b){ const u64 H=0x8080808080808080ULL; return ((a&~H)+(b&~H))^((a^b)&H);} 
Poly mul(const Poly&a,const Poly&b){ Poly c; c.reserve(a.size()*b.size()); for(auto&x:a)for(auto&y:b)c.push_back({addk(x.first,y.first),x.second*y.second}); sort(c.begin(),c.end(),[](auto&p,auto&q){return p.first<q.first;}); size_t k=0; for(size_t i=0;i<c.size();){u128 s=0;size_t j=i;while(j<c.size()&&c[j].first==c[i].first)s+=c[j++].second; c[k++]={c[i].first,s}; i=j;} c.resize(k); return c;}
// expansions of all diagonals via Ptolemy: matching on triangles: compute by cutting: p_ab, using first crossed diagonal
map<pair<int,int>,Poly> memo; map<pair<int,int>,int> idx; 
u64 unit(int i,int s){ return (u64)(uint8_t)(s)<<(8*i);} 
const Poly& P(int a,int b){ if(a>b)swap(a,b); auto it=memo.find({a,b}); if(it!=memo.end())return it->second; 
 Poly r; if(b-a==1||b-a==N-1) r={{0,1}}; else if(idx.count({a,b})) r={{unit(idx[{a,b}],1),1}}; else {
  // crossed diagonal (c,d) closest to a : the triangle at a containing the segment
  pair<int,int> best(-1,-1); for(auto&e:idx){int c=e.first.first,d=e.first.second; if(!cross(a,b,c,d))continue; 
    auto isE=[&](int u,int v){ if(u>v)swap(u,v); return v-u==1||v-u==N-1||idx.count({u,v});}; if(isE(a,c)&&isE(a,d)){best={c,d};}}
  int c=best.first,d=best.second; assert(c>=0); // p_ab p_cd = p_ac p_bd + p_ad p_bc
  Poly l=mul(P(a,c),P(b,d)),m=mul(P(a,d),P(b,c)); l.insert(l.end(),m.begin(),m.end()); r=mul(l,Poly{{unit(idx[{c,d}],-1),1}});
 } return memo[{a,b}]=r; }
struct Res{double worst; int j; u64 key; bool viol; bool gap;};
Res check(const Poly&p){ Res R{-1e9,-1,0,false,false}; int m=p.size(); 
 for(int j=0;j<n;j++){ u64 e=unit(j,1); 
  // map keys: binary search
  auto find=[&](u64 k)->u128{ auto it=lower_bound(p.begin(),p.end(),k,[](auto&q,u64 v){return q.first<v;}); return it!=p.end()&&it->first==k?it->second:0;};
  for(int i=0;i<m;i++){ u64 k1=addk(p[i].first,e),k2=addk(k1,e); u128 c=find(k2); if(!c)continue; u128 b=find(k1); if(!b){R.gap=R.viol=true;R.worst=1e9;R.j=j;R.key=k1;return R;}
    long double r=(long double)p[i].second/(long double)b*((long double)c/(long double)b); double v=log((double)r); if(v>R.worst){R.worst=v;R.j=j;R.key=k1;if(r>1+1e-12L)R.viol=true;} } }
 return R;}
int main(int c,char**v){ n=atoi(v[1]);double T=atof(v[2]);rng.seed(atoi(v[3]));int me=atoi(v[4]);size_t lim=atoi(v[5]);N=n+3; auto t0=clock(); long cnt=0; map<int,double> bestdeg; double gw=-1e9; 
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){ Tri A,B; rt(0,N-1,A); 
  // skip fans (proved)
  vector<int>dg(N,0); for(auto&e:A)dg[e.first]++,dg[e.second]++; if(*max_element(dg.begin(),dg.end())==n)continue;
  idx.clear();memo.clear(); for(int i=0;i<n;i++)idx[A[i]]=i; rt(0,N-1,B); Tri C; for(auto&e:B)if(!idx.count(e))C.push_back(e); if(C.empty())continue; int m=C.size(); vector<int> a(m,0); 
  auto eval=[&](const vector<int>&a,Res&R){ Poly p={{0,1}}; double lg=0; for(int i=0;i<m;i++){auto&q=P(C[i].first,C[i].second);double s=0;for(auto&t:q)s+=t.second;lg+=a[i]*log2(s);} if(lg>120)return false; 
    for(int i=0;i<m;i++)for(int t=0;t<a[i];t++){p=mul(p,P(C[i].first,C[i].second)); if(p.size()>lim)return false;} R=check(p); cnt++; return true;};
  for(int i=0;i<m;i++)a[i]=rng()%3?rng()%3:rng()%(me+1); Res R; if(!eval(a,R))continue; 
  auto rep=[&](const vector<int>&a,const Res&R){ if(R.worst>gw||R.viol){gw=max(gw,R.worst);printf("%s worst log ratio %.6f j=%d T=",R.viol?"VIOLATION":"best",R.worst,R.j);for(auto&e:A)printf("(%d,%d)",e.first,e.second);printf(" M=");for(int i=0;i<m;i++)printf("(%d,%d)^%d ",C[i].first,C[i].second,a[i]);printf(" exp");for(int i=0;i<n;i++)printf(" %d",(int)(int8_t)(R.key>>(8*i)));puts("");fflush(stdout);if(R.viol)exit(0);}};
  rep(a,R);
  for(int s=0;s<25;s++){ auto b=a; int i=rng()%m; b[i]+=(rng()%2?1:-1)*(1+(rng()%4==0)); if(b[i]<0||b[i]>me)continue; Res Q; if(!eval(b,Q))continue; rep(b,Q); if(Q.worst>=R.worst){a=b;R=Q;} }
 }
 printf("done n=%d count=%ld best=%.6f\n",n,cnt,gw);
}
