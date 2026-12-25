// Search for a finite "unavoidable configuration" tree.
// A closed Euler tour is cut at some positions. Config = cyclic list of segments (tour order), each with the label of
// its start vertex and the type of its length: 0 = exactly 1, 1/2/3 = at least 2 and residue 1/2/0 mod 3.
// cl[v]=1: every visit of the tour to vertex v is a cut ("closed"); cl[v]=0: some visit is not a cut ("open").
// Segments are coloured a, a+d, a+2d, ... (mod 3).
#include <bits/stdc++.h>
using namespace std;
struct Seg{int u,t;};
struct Cfg{vector<int> cl; vector<Seg> s;};
static int res(int t){return t==0?1:t%3;}
bool solveC(const Cfg&c, vector<int>*out=nullptr){
  int n=c.cl.size(),m=c.s.size();
  auto U=[&](int i){return c.s[i].u;}; auto W=[&](int i){return c.s[(i+1)%m].u;};
  vector<int> deg(n,0); for(int i=0;i<m;i++)deg[U(i)]+=2;
  vector<array<int,3>> cnt(n,{0,0,0}); vector<int> col(m),ord; vector<char> used(m,0),seen(n,0);
  while((int)ord.size()<m){int b=-1,bs=-1;for(int i=0;i<m;i++)if(!used[i]){int sc=seen[U(i)]+seen[W(i)];if(sc>bs){bs=sc;b=i;}}used[b]=1;ord.push_back(b);seen[U(b)]=seen[W(b)]=1;}
  vector<vector<int>> chk(m); vector<int> last(n,0);
  for(int k=0;k<m;k++)last[U(ord[k])]=last[W(ord[k])]=k;
  for(int i=0;i<m;i++)chk[max(last[U(i)],last[W(i)])].push_back(i);
  auto x=[&](int v,int i){return cnt[v][i]-deg[v]/2;};
  auto endok=[&](int v,int cc,int nx){for(int i=0;i<3;i++)if(x(v,i)+((i==cc||i==nx)?0:-1)>(i==cc?1:-1))return false;return true;};
  function<bool(int)> rec=[&](int k)->bool{
    if(k==m)return true;
    int i=ord[k],t=c.s[i].t,u=U(i),w=W(i); int opts=t==0?3:6; if(k==0)opts=t==0?1:2;
    for(int o=0;o<opts;o++){
      int a,b; if(t==0)a=b=o;else{a=o/2;int d=o%2?2:1;b=(a+d*(res(t)+2))%3;}
      col[i]=o;cnt[u][a]++;cnt[w][b]++;
      bool ok=cnt[u][a]<=deg[u]/2+(c.cl[u]?1:0)&&cnt[w][b]<=deg[w]/2+(c.cl[w]?1:0);
      if(ok)for(int j:chk[k]){int q=col[j],T=c.s[j].t;
        if(T==0){for(int z=0;z<3;z++)if(x(U(j),z)+x(W(j),z)>(z==q?1:-1))ok=false;}
        else{int A=q/2,d=q%2?2:1,B=(A+d*(res(T)+2))%3;if(!endok(U(j),A,(A+d)%3)||!endok(W(j),B,(B+3-d)%3))ok=false;}
        if(!ok)break;}
      if(ok&&rec(k+1))return true;
      cnt[u][a]--;cnt[w][b]--;}
    return false;};
  bool r=rec(0); if(r&&out)*out=col; return r;}
bool simple(const Cfg&c){int m=c.s.size();set<pair<int,int>>S;for(int i=0;i<m;i++)if(c.s[i].t==0){int a=c.s[i].u,b=c.s[(i+1)%m].u;if(a==b)return false;if(!S.insert(minmax(a,b)).second)return false;}return true;}
string canon(const Cfg&c){ // relabel by first occurrence, minimise over rotations and reversal
  int m=c.s.size();string best;
  for(int r=0;r<2;r++)for(int o=0;o<m;o++){string t;map<int,int>mp;
    for(int k=0;k<m;k++){int i=r?((o-k)%m+m)%m:(o+k)%m;int u=c.s[i].u;int ty=r?c.s[(i+m-1)%m].t:c.s[i].t;
      auto it=mp.emplace(u,mp.size()).first;t+=char('a'+it->second);t+=char('0'+c.cl[u]);t+=char('0'+ty);}
    if(best.empty()||t<best)best=t;}
  return best;}
Cfg ins(const Cfg&x,int k,int y,int p,int q){Cfg z=x;z.s[k].t=p;z.s.insert(z.s.begin()+k+1,Seg{y,q});return z;}
// op k<100: cut one edge after the start of segment k.  op 100+u: cut at a further visit of the open label u.
vector<Cfg> raw(const Cfg&c,int op){vector<Cfg> out;int n=c.cl.size();
  if(op<100){int t=c.s[op].t;for(int rt=0;rt<4;rt++)if((1+res(rt))%3==res(t)){
      for(int b=1;b>=0;b--){Cfg z=ins(c,op,n,0,rt);z.cl.push_back(b);out.push_back(z);}
      for(int u=0;u<n;u++)if(!c.cl[u])for(int b=1;b>=0;b--){Cfg z=ins(c,op,u,0,rt);z.cl[u]=b;out.push_back(z);}}}
  else{int u=op-100;for(size_t j=0;j<c.s.size();j++)if(c.s[j].t)for(int p=0;p<4;p++)for(int q=0;q<4;q++)if((res(p)+res(q))%3==res(c.s[j].t))
      for(int b=1;b>=0;b--){Cfg z=ins(c,j,u,p,q);z.cl[u]=b;out.push_back(z);}}
  return out;}
string show(const Cfg&c){string t;for(int z:c.cl)t+=char('0'+z);t+=" ";for(auto&e:c.s)t+=to_string(e.u)+":"+to_string(e.t)+" ";return t;}
struct Info{bool sol;int fail=-1,ok=1000,op=-1;};unordered_map<string,Info> M;int LIM;
bool prove(const Cfg&c,int depth){
  if(!simple(c))return true;
  string k=canon(c);auto it=M.find(k);if(it==M.end())it=M.emplace(k,Info{solveC(c)}).first;
  if(it->second.sol||it->second.ok<=depth)return true; if(depth<=0||it->second.fail>=depth)return false;
  vector<int> cand;int n=c.cl.size();vector<int> v(n,0);bool lng=false;for(auto&e:c.s){v[e.u]++;lng|=e.t!=0;}
  if(!lng){bool cl=true;for(int z:c.cl)cl&=z;if(cl){printf("FINITE COUNTEREXAMPLE %s\n",show(c).c_str());exit(1);}return true;}
  int single=-1;for(int u=0;u<n;u++)if(!c.cl[u]&&v[u]==1)single=u;
  vector<pair<int,int>> ops;
  auto cost=[&](int op){int b=0;set<string>S;for(auto&x:raw(c,op))if(simple(x)){string q=canon(x);if(!S.insert(q).second)continue;auto jt=M.find(q);if(jt==M.end())jt=M.emplace(q,Info{solveC(x)}).first;if(!jt->second.sol)b++;}return b;};
  if(single>=0)ops.push_back({0,100+single});
  else{for(size_t i=0;i<c.s.size();i++)if(c.s[i].t)ops.push_back({cost(i),(int)i});for(int u=0;u<n;u++)if(!c.cl[u])ops.push_back({cost(100+u),100+u});}
  sort(ops.begin(),ops.end());int tried=0;
  for(auto&o:ops){if(single<0&&o.first&&depth==1)break;if(++tried>LIM)break;bool all=true;int nd=single>=0?depth:depth-1; // revealing a second visit is free
    for(auto&x:raw(c,o.second))if(!prove(x,nd)){all=false;break;}
    if(all){auto&I=M[k];I.ok=depth;return true;}}
  M[k].fail=depth;return false;}
struct T{int kind;vector<int> col;int op;vector<T> ch;long size=1;};
// smallest tree size within the depth bound (memoised on the canonical form); -1 = not provable
unordered_map<string,long> SZ;int LB;
vector<int> opsOf(const Cfg&c,bool&single){int n=c.cl.size();vector<int> v(n,0);for(auto&e:c.s)v[e.u]++;single=false;
  for(int u=0;u<n;u++)if(!c.cl[u]&&v[u]==1){single=true;return {100+u};}
  vector<pair<int,int>> o;auto add=[&](int op){int b=0;for(auto&x:raw(c,op))if(simple(x)&&!prove(x,0))b++;o.push_back({b,op});};
  for(size_t i=0;i<c.s.size();i++)if(c.s[i].t)add(i);for(int u=0;u<n;u++)if(!c.cl[u])add(100+u);
  sort(o.begin(),o.end());vector<int> r;for(int i=0;i<(int)o.size()&&i<LB;i++)r.push_back(o[i].second);return r;}
long size_(const Cfg&c,int depth){
  if(!simple(c))return 1;if(prove(c,0))return 1;if(!prove(c,depth))return -1;
  string k=canon(c)+"@"+to_string(depth);auto it=SZ.find(k);if(it!=SZ.end())return it->second;
  bool single;long best=-1;auto ops=opsOf(c,single);int nd=single?depth:depth-1;if(nd<0)return -1;
  for(int op:ops){long t=1;for(auto&x:raw(c,op)){long z=size_(x,nd);if(z<0){t=-1;break;}t+=z;if(best>=0&&t>=best){t=-1;break;}}if(t>=0&&(best<0||t<best))best=t;}
  return SZ[k]=best;}
bool build(const Cfg&c,int depth,T&t){
  if(!simple(c)){t=T{1,{},0,{}};return true;}
  vector<int> col;if(solveC(c,&col)){t=T{0,col,0,{}};return true;}
  long want=size_(c,depth);if(want<0)return false;bool single;auto ops=opsOf(c,single);int nd=single?depth:depth-1;
  for(int L:{0,1}){ if(L){ops.clear();for(size_t i=0;i<c.s.size();i++)if(c.s[i].t)ops.push_back(i);for(size_t u=0;u<c.cl.size();u++)if(!c.cl[u])ops.push_back(100+u);}
  for(int op:ops){long s=1;bool ok=true;auto ch=raw(c,op);for(auto&x:ch){long z=size_(x,nd);if(z<0||s+z>want){ok=false;break;}s+=z;}if(!ok||s!=want)continue;
    t=T{2,{},op,{}};for(auto&x:ch){T z;if(!build(x,nd,z))return false;t.size+=z.size;t.ch.push_back(z);}return true;}}
  return false;}
void pr(FILE*f,const T&t){if(t.kind==0){fprintf(f,"c[");for(size_t i=0;i<t.col.size();i++)fprintf(f,"%s%d",i?",":"",t.col[i]);fprintf(f,"]");}
  else if(t.kind==1)fprintf(f,"b");else{fprintf(f,"e%d(",t.op);for(size_t i=0;i<t.ch.size();i++){if(i)fprintf(f," ");pr(f,t.ch[i]);}fprintf(f,")");}}
int main(int argc,char**argv){int D=atoi(argv[1]);LIM=atoi(argv[2]);LB=argc>4?atoi(argv[4]):3;FILE*f=argc>3?fopen(argv[3],"w"):nullptr;
  for(int cl=1;cl>=0;cl--)for(int t=0;t<4;t++){Cfg c{{cl},{{0,t}}};bool done=false;
    for(int d=0;d<=D&&!done;d++){done=prove(c,d);printf("%s depth %d: %d  configs %zu\n",show(c).c_str(),d,done,M.size());fflush(stdout);
      if(done&&f){T z;bool r=build(c,d,z);printf("  built %d size %ld\n",r,z.size);fflush(stdout);fprintf(f,"%s| ",show(c).c_str());pr(f,z);fprintf(f,"\n");}}}
}
