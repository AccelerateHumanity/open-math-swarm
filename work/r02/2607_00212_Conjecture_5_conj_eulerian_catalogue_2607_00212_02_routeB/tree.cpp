// Unavoidable-configuration search.
// Config: closed Euler tour cut at "chosen" vertices. Segments = trails between chosen visits.
// label: 1 = exactly one edge ("E"), or long (>=2 edges) with residue 0,1,2 -> codes 0:E, 1:res1, 2:res2, 3:res0
// Colour each long segment monotonically (a, a+d, a+2d, ...). Unchosen vertices then have x_i<=0,
// with x_i=0 only possible for colours in the transit.
#include <bits/stdc++.h>
using namespace std;
struct Seg{int u,v,t;};               // t: 0 exact one, 1,2,3 residue (3=0 mod 3)
struct Cfg{int n; vector<int> d2; vector<Seg> s;}; // d2[v]=1 : degree exactly 2
static int res(int t){return t%3;}
long long nsolve=0;
bool solveC(const Cfg&c, vector<int>*out=nullptr){
  nsolve++;
  int n=c.n,m=c.s.size();
  vector<int> deg(n,0); for(auto&e:c.s){deg[e.u]++;deg[e.v]++;}
  vector<int> rem=deg; vector<array<int,3>> cnt(n,{0,0,0});
  // order: BFS-like by index
  vector<int> col(m); // for E: a ; for long: a*2+dirbit
  // order segments to finish vertices early
  vector<int> ord; vector<char> used(m,0); vector<char> seen(n,0); 
  while((int)ord.size()<m){int b=-1,bs=-1;for(int i=0;i<m;i++)if(!used[i]){int sc=seen[c.s[i].u]+seen[c.s[i].v]; if(sc>bs){bs=sc;b=i;}}used[b]=1;ord.push_back(b);seen[c.s[b].u]=seen[c.s[b].v]=1;}
  vector<vector<int>> chk(m); // edges checkable at a step
  {vector<int> last(n,0);for(int k=0;k<m;k++){last[c.s[ord[k]].u]=k;last[c.s[ord[k]].v]=k;}
   for(int i=0;i<m;i++)chk[max(last[c.s[i].u],last[c.s[i].v])].push_back(i);}
  auto x=[&](int v,int i){return cnt[v][i]-deg[v]/2;};
  auto endok=[&](int v,int cc,int nx){for(int i=0;i<3;i++){ if(i==cc){if(x(v,i)>1)return false;} else {int far=(i==nx)?0:-1; if(x(v,i)+far>-1)return false;}}return true;};
  function<bool(int)> rec=[&](int k)->bool{
    if(k==m)return true;
    int i=ord[k];const Seg&e=c.s[i];
    int opts=e.t==0?3:6; if(k==0)opts=e.t==0?1:2;
    for(int o=0;o<opts;o++){
      int a,b;
      if(e.t==0){a=b=o;}else{a=o/2;int d=o%2?2:1;b=(a+d*(res(e.t)+2))%3;}
      col[i]=o;cnt[e.u][a]++;cnt[e.v][b]++;
      bool ok=cnt[e.u][a]<=deg[e.u]/2+1&&cnt[e.v][b]<=deg[e.v]/2+1;
      if(ok)for(int j:chk[k]){const Seg&f=c.s[j];int q=col[j];
        if(f.t==0){for(int z=0;z<3&&ok;z++){int s=x(f.u,z)+x(f.v,z);if(s>(z==q?1:-1))ok=false;}}
        else{int A=q/2,d=q%2?2:1,B=(A+d*(res(f.t)+2))%3; if(!endok(f.u,A,(A+d)%3)||!endok(f.v,B,(B+3-d)%3))ok=false;}
        if(!ok)break;}
      if(ok&&rec(k+1))return true;
      cnt[e.u][a]--;cnt[e.v][b]--;
    }
    return false;};
  bool r=rec(0); if(r&&out)*out=col; return r;
}
string canon(const Cfg&c){ // canonical under vertex perms (refined by degree signature)
  int n=c.n; vector<string> sg(n);
  for(int v=0;v<n;v++){string t;vector<string> l;for(auto&e:c.s){if(e.u==v&&e.v==v)l.push_back(string("L")+char('0'+e.t));else if(e.u==v||e.v==v)l.push_back(string("e")+char('0'+e.t));}sort(l.begin(),l.end());t=char('0'+c.d2[v]);for(auto&z:l)t+=z;sg[v]=t;}
  for(int it=0;it<3;it++){vector<string> s2(n);for(int v=0;v<n;v++){vector<string>l;for(auto&e:c.s){if(e.u==v&&e.v!=v)l.push_back(char('0'+e.t)+sg[e.v]);if(e.v==v&&e.u!=v)l.push_back(char('0'+e.t)+sg[e.u]);}sort(l.begin(),l.end());string t=sg[v]+"(";for(auto&z:l)t+=z+",";s2[v]=t+")";}
    // compress
    vector<string>u=s2;sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());
    vector<string> w(n);for(int v=0;v<n;v++){char b[8];snprintf(b,8,"%02d",(int)(lower_bound(u.begin(),u.end(),s2[v])-u.begin()));w[v]=b;} 
    // keep original info via order in u (deterministic by isomorphism)
    sg=w;}
  vector<int> p(n);iota(p.begin(),p.end(),0);sort(p.begin(),p.end(),[&](int a,int b){return sg[a]<sg[b];});
  string best;
  function<void(int)> go=[&](int i){ if(i==n){vector<int>q(n);for(int k=0;k<n;k++)q[p[k]]=k;vector<string> l;for(auto&e:c.s){int a=q[e.u],b=q[e.v];if(a>b)swap(a,b);l.push_back(string()+char('a'+a)+char('a'+b)+char('0'+e.t));}sort(l.begin(),l.end());string t;for(int k=0;k<n;k++)t+=char('0'+c.d2[p[k]]);for(auto&z:l)t+=z;if(best.empty()||t<best)best=t;return;}
    for(int j=i;j<n&&true;j++){if(sg[p[j]]!=sg[p[i]])continue;swap(p[i],p[j]);go(i+1);swap(p[i],p[j]);}};
  go(0);return best;
}
bool adj(const Cfg&c,int u,int v){if(u==v)return true;for(auto&e:c.s)if(e.t==0&&((e.u==u&&e.v==v)||(e.u==v&&e.v==u)))return true;return false;}
bool simple(const Cfg&c){for(size_t i=0;i<c.s.size();i++)if(c.s[i].t==0){if(c.s[i].u==c.s[i].v)return false;for(size_t j=0;j<i;j++)if(c.s[j].t==0&&minmax(c.s[i].u,c.s[i].v)==minmax(c.s[j].u,c.s[j].v))return false;}return true;}
bool noD2=false;
// expand segment si at its end 'side' ; returns children
vector<Cfg> expand(const Cfg&c,int si,int side){
  vector<Cfg> out; Seg s=c.s[si]; int v=side?s.v:s.u, w=side?s.u:s.v;
  Cfg b=c; b.s.erase(b.s.begin()+si);
  int rr=(res(s.t)+2)%3; vector<int> rests; if(rr==1){rests={0,1};}else rests={rr==0?3:2};
  auto push=[&](Cfg&x){if(simple(x))out.push_back(x);};
  for(int rt:rests){
    if(!noD2){Cfg x=b;x.d2.push_back(1);x.n++;x.s.push_back({v,b.n,0});x.s.push_back({b.n,w,rt});push(x);}
    for(int u=0;u<c.n;u++)if(!c.d2[u]&&!adj(b,u,v)){Cfg x=b;x.s.push_back({v,u,0});x.s.push_back({u,w,rt});push(x);}
    Cfg y=b;y.d2.push_back(0);y.n++;int Y=b.n;y.s.push_back({v,Y,0});y.s.push_back({Y,w,rt});
    for(size_t j=0;j<y.s.size();j++)if(y.s[j].t){Seg f=y.s[j];
      for(int p=0;p<4;p++)for(int q=0;q<4;q++){int rp=p==0?1:p%3,rq=q==0?1:q%3; if((rp+rq)%3!=res(f.t))continue;
        Cfg z=y;z.s.erase(z.s.begin()+j);z.s.push_back({f.u,Y,p});z.s.push_back({Y,f.v,q});push(z);}}
  }
  return out;}
unordered_map<string,int> failD; unordered_map<string,int> okD; unordered_map<string,char> solv;
bool sol(const Cfg&c,const string&k){auto it=solv.find(k);if(it!=solv.end())return it->second;bool r=solveC(c);solv[k]=r;return r;}
string show(const Cfg&c){string t="n="+to_string(c.n)+" d2:";for(int z:c.d2)t+=char('0'+z);const char*L[]={"E","1","2","0"};for(auto&e:c.s)t+=" "+to_string(e.u)+"-"+to_string(e.v)+":"+L[e.t];return t;}
bool prove(const Cfg&c,int depth){
  string k=canon(c); if(sol(c,k))return true;
  auto o=okD.find(k); if(o!=okD.end()&&o->second<=depth)return true;
  auto f=failD.find(k); if(f!=failD.end()&&f->second>=depth)return false;
  bool lng=false;for(auto&e:c.s)if(e.t)lng=true;
  if(!lng){printf("FINITE COUNTEREXAMPLE %s\n",show(c).c_str());exit(1);}
  if(depth==0){return false;}
  struct Op{int cnt;vector<Cfg> ch;};vector<Op> ops;
  for(size_t i=0;i<c.s.size();i++)if(c.s[i].t)for(int sd=0;sd<2;sd++){
    auto ch=expand(c,i,sd);vector<Cfg> bad;set<string> S;for(auto&x:ch){string kk=canon(x);if(!S.insert(kk).second)continue;if(!sol(x,kk))bad.push_back(x);}
    if(bad.empty()){okD[k]=depth;return true;}
    ops.push_back({(int)bad.size(),bad});}
  if(depth>1){sort(ops.begin(),ops.end(),[](const Op&a,const Op&b){return a.cnt<b.cnt;});
    int tried=0;
    for(auto&op:ops){ if(++tried>4)break; bool all=true;for(auto&x:op.ch)if(!prove(x,depth-1)){all=false;break;}if(all){okD[k]=depth;return true;}}}
  failD[k]=depth;return false;}
int main(int argc,char**argv){int D=atoi(argv[1]);noD2=argc>2&&atoi(argv[2]);
  int st[4][2]={{3,1},{2,2},{1,1},{3,2}};
  for(auto&p:st){Cfg c{1,{0},{{0,0,p[0]},{0,0,p[1]}}};
    printf("start %s solvable=%d\n",show(c).c_str(),solveC(c));
    for(int d=1;d<=D;d++){bool r=prove(c,d);printf("  depth %d: %d  (configs %zu, ok %zu, fail %zu)\n",d,r,solv.size(),okD.size(),failD.size());fflush(stdout);
      if(!r&&d==1){for(int sd=0;sd<2;sd++)for(size_t i=0;i<2;i++){auto ch=expand(c,i,sd);int b=0;for(auto&x:ch)if(!solveC(x)){b++;if(sd==0)printf("    unsolved after expanding %zu: %s\n",i,show(x).c_str());}printf("   seg %zu side %d: %d/%zu bad\n",i,sd,b,ch.size());}}
      if(r)break;}}
}
