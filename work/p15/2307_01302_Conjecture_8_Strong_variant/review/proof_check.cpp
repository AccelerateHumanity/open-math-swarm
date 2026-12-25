// Independent check for the PROOF review of Conjecture 8 (arXiv:2307.01302).
// mode "search n k": all k-letter automata, first letter non-permutational up to conjugacy, letters allowed by the conjecture.
// mode "relax n": two letters, type (3) relaxed (cycle of any size / any number of non-cycle components).
// mode "lemma n step": primitive non-synchronizing automata {a,b}, a = non-permutational letter of type (3) or deficiency 1,
//   b ARBITRARY (every step-th map); checks steps 0-5 of the proof for the letter a. These are not vacuous.
// mode "local n step": the same, but instead of primitivity only facts 0a and 0b are assumed (that is all steps 0d-5 use).
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int n;
int kind(const V&t,int&cyc,int&noncyc){ // 0 perm,1 def1 only,2 type3 (nonperm),3 other ; cyc = largest cycle of non-cycle components
  set<int> im(t.begin(),t.end()); V comp(n); iota(comp.begin(),comp.end(),0);
  for(int r=0;r<n;r++)for(int i=0;i<n;i++){int m=min(comp[i],comp[t[i]]); comp[i]=comp[t[i]]=m;}
  for(int r=0;r<n;r++)for(int i=0;i<n;i++)comp[i]=comp[comp[i]];
  // fixpoint of merging
  bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(comp[i]!=comp[t[i]]){int m=min(comp[i],comp[t[i]]),M=max(comp[i],comp[t[i]]);for(int&c:comp)if(c==M)c=m;ch=true;}}
  V per(n,0);for(int i=0;i<n;i++){int x=i;for(int k=1;k<=n;k++){x=t[x];if(x==i){per[i]=k;break;}}}
  set<int> bad;for(int i=0;i<n;i++)if(!per[i])bad.insert(comp[i]);
  cyc=0;for(int i=0;i<n;i++)if(per[i]&&bad.count(comp[i]))cyc=max(cyc,per[i]);
  noncyc=bad.size(); if((int)im.size()==n)return 0; if(noncyc==1&&cyc<=2)return 2; if((int)im.size()==n-1)return 1; return 3;}
bool sync(const vector<const V*>&L){ bool g[8][8]={};int c=0;for(int i=0;i<n;i++)g[i][i]=1;bool ch=true;
  while(ch){ch=false;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!g[i][j])for(auto t:L)if(g[(*t)[i]][(*t)[j]]){g[i][j]=g[j][i]=1;c++;ch=true;break;}}
  return c==n*(n-1)/2;}
bool prim(const vector<const V*>&L){ for(int i=0;i<n;i++)for(int j=0;j<i;j++){V p(n);iota(p.begin(),p.end(),0);p[i]=j;bool ch=true;
   while(ch){ch=false;for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(p[x]==p[y])for(auto t:L){int u=p[(*t)[x]],v=p[(*t)[y]];if(u!=v){for(int&z:p)if(z==u)z=v;ch=true;}}}
   for(int z:p)if(z!=p[0])return false;} return true;}
vector<V> all(){vector<V>r;V t(n,0);while(1){r.push_back(t);int i=0;while(i<n&&++t[i]==n)t[i++]=0;if(i==n)break;}return r;}
bool isrep(const V&t){V s(n);iota(s.begin(),s.end(),0);V u(n);do{for(int i=0;i<n;i++)u[s[i]]=s[t[i]];if(u<t)return false;}while(next_permutation(s.begin(),s.end()));return true;}
V mul(const V&f,const V&g){V h(n);for(int i=0;i<n;i++)h[i]=g[f[i]];return h;} // first f then g
#define REQ(c,s) if(!(c)){printf("FAIL %s\n",s);exit(1);}
int main(int ac,char**av){string mode=av[1];n=atoi(av[2]);int k=ac>3?atoi(av[3]):2;auto M=all();
 vector<int> kd(M.size()),cy(M.size()),nc(M.size());for(size_t i=0;i<M.size();i++)kd[i]=kind(M[i],cy[i],nc[i]);
 bool loc=mode=="local";
 if(mode!="lemma"&&!loc){ bool rel=mode=="relax"; vector<const V*>A,R;int n3=0;
  for(size_t i=0;i<M.size();i++)if(kd[i]<3||rel){A.push_back(&M[i]);if(kd[i]&&isrep(M[i]))R.push_back(&M[i]),n3+=(kd[i]==2&&cy[i]==2);}
  long tot=0,ns=0,ps=0,bad=0; map<string,long>why;
  function<void(vector<const V*>&,size_t)> rec=[&](vector<const V*>&L,size_t st){ if(sync(L)){tot++;return;}
   if((int)L.size()==k){tot++;ns++;if(prim(L)){bad++;int x,y;string w;for(auto t:L){int q=kind(*t,x,y);w+=q==0?" P":q==1?" D":q==2?" T":" other(cyc"+to_string(x)+",noncyc"+to_string(y)+")";}why[w]++;}return;}
   for(size_t i=st;i<A.size();i++){L.push_back(A[i]);rec(L,i);L.pop_back();}};
  for(auto r:R){vector<const V*>L{r};rec(L,0);}
  printf("%s n=%d k=%d letters=%zu first-letter classes=%zu (2-cycle type3: %d) visited=%ld nonsync=%ld PRIMITIVE NONSYNC=%ld\n",av[1],n,k,A.size(),R.size(),n3,tot,ns,bad);
  for(auto&w:why)printf("   %s : %ld\n",w.first.c_str(),w.second); return 0;}
 long cnt=0,wn=0,dl=0,nonR=0,big=0,coll=0; int step=k;
 for(size_t ai=0;ai<M.size();ai++){ if(kd[ai]!=1&&kd[ai]!=2)continue; const V&a=M[ai]; if(!isrep(a))continue;
  for(size_t bi=0;bi<M.size();bi+=step){ vector<const V*>L{&a,&M[bi]}; if(sync(L)||(!loc&&!prim(L)))continue; V id(n);iota(id.begin(),id.end(),0); set<V> G{id};vector<V>q{id};for(size_t i=0;i<q.size();i++)for(auto t:L){V h=mul(q[i],*t);if(G.insert(h).second)q.push_back(h);}
   size_t rk=n;for(auto&f:q)rk=min(rk,set<int>(f.begin(),f.end()).size()); vector<V>I;for(auto&f:q)if(set<int>(f.begin(),f.end()).size()==rk)I.push_back(f);
   bool h=true;for(int x=0;x<n&&h;x++){bool cov=false;for(auto&m:I)cov|=count(m.begin(),m.end(),x)>0;h&=cov;for(int y=0;y<x&&h;y++){bool d=false;for(auto&m:I)d|=m[x]!=m[y];h&=d;}}
   if(!h){REQ(loc,"0a/0b");continue;} // primitive automata must satisfy 0a (hst) and 0b (hcov)
   if(!(kd[ai]==2&&cy[ai]==2)){dl++;continue;} // steps 1, 2 say this never happens
   cnt++;
   if(q.size()<400)for(auto&f:q)for(int x=0;x<n;x++){bool u=false;for(auto&g:q)if(g[f[x]]==x){u=true;break;}REQ(u,"0d");}
   V e=a;while(mul(e,e)!=e)e=mul(e,a); vector<char>C(n);int r=-1;for(int x=0;x<n;x++)if(e[x]!=x)r=e[x];int r2=a[r];REQ(a[r2]==r&&r!=r2,"cycle");
   for(int x=0;x<n;x++)C[x]=(e[x]==r||e[x]==r2);
   auto key=[&](int x,int y){V s;for(auto&m:I){s.push_back(min(m[x],m[y]));s.push_back(max(m[x],m[y]));}return s;};
   map<pair<int,int>,V>K;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){bool un=true;for(auto&m:I)un&=m[x]!=m[y];if(un)K[{x,y}]=key(x,y);}
   auto S=[&](int x,int y){return make_pair(min(x,y),max(x,y));};
   REQ(K.count(S(r,r2)),"R unmerged");V KR=K[S(r,r2)]; map<V,int>mult;for(auto&p:K)mult[p.second]++;
   for(int c=0;c<n;c++)if(e[c]!=c){bool ok=false;for(int y=0;y<n;y++)if(y!=c&&e[y]!=y&&K.count(S(c,y))&&K[S(c,y)]==KR)ok=true;REQ(ok,"(*)");}
   for(auto&p:K){int x=p.first.first,y=p.first.second;bool R=p.second==KR; if(C[x]&&C[y])REQ(R,"(C)");
     bool W=mult[p.second]>1; if(!W)continue;wn++; if(!R){nonR++;REQ(e[x]==x&&e[y]==y,"step3");} auto pa=S(a[x],a[y]);REQ(K.count(pa)&&mult[K[pa]]>1,"step4");
     for(auto&s:K)if(mult[s.second]>1){auto sa=S(a[s.first.first],a[s.first.second]);if(K[sa]==K[pa])REQ(s.second==p.second,"step5");if(sa==pa&&s.first!=p.first)coll++;}}
  }}
 printf("%s n=%d step=%d: nonsync {a,b} with a of type (3), 2-cycle: %ld; with a of deficiency 1 or loop type (3): %ld; W-pairs tested %ld, not ~R: %ld, collisions Aa=Ba: %ld; all checks passed\n",av[1],n,step,cnt,dl,wn,nonR,coll);}
