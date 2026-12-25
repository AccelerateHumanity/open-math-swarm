// random dot products of snarks -> random critical subgraphs -> count degree-2 vertices of nondecomposable ones
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,2>> G; mt19937 R; int rnd(int k){return R()%k;}
int NN(const G&g){int n=0;for(auto&e:g)n=max({n,e[0]+1,e[1]+1});return n;}
long nodes;
// 3-edge-colourable? DSATUR on edges
bool col(const G&g){int n=NN(g),m=g.size(); vector<vector<int>> in(n); for(int i=0;i<m;i++){in[g[i][0]].push_back(i);in[g[i][1]].push_back(i);}
 vector<int>c(m,-1),us(n,0); int st=-1; for(int v=0;v<n;v++)if(in[v].size()==3){st=v;break;} if(st<0)return true; // caller treats separately
 int left=m; auto set=[&](int e,int k){c[e]=k;us[g[e][0]]^=1<<k;us[g[e][1]]^=1<<k;left--;}; auto un=[&](int e){int k=c[e];c[e]=-1;us[g[e][0]]^=1<<k;us[g[e][1]]^=1<<k;left++;};
 for(int k=0;k<3;k++)set(in[st][k],k);
 function<bool()> go=[&]()->bool{ nodes++; if(!left)return true; int b=-1,bc=4,bm=0; for(int e=0;e<m;e++)if(c[e]<0){int f=7&~(us[g[e][0]]|us[g[e][1]]);int k=__builtin_popcount(f); if(!k)return false; int u=us[g[e][0]]|us[g[e][1]]; if(k<bc||(k==bc&&u&&b<0)){bc=k;b=e;bm=f;if(k==1)break;}}
  for(int k=0;k<3;k++)if(bm>>k&1){set(b,k); if(go())return true; un(b);} return false;}; return go();}
G relabel(const G&g){map<int,int>M; G h; for(auto e:g){for(int k=0;k<2;k++){auto it=M.emplace(e[k],(int)M.size()).first;e[k]=it->second;}h.push_back(e);}return h;}
G dot(G a,G b){ // a minus two independent edges, b minus adjacent x,y
 int n=NN(a); a=G(a); for(;;){int i=rnd(a.size()),j=rnd(a.size()); auto e=a[i],f=a[j]; if(i==j||e[0]==f[0]||e[0]==f[1]||e[1]==f[0]||e[1]==f[1])continue;
  if(i<j)swap(i,j); a.erase(a.begin()+i);a.erase(a.begin()+j); int k=rnd(b.size()); int x=b[k][0],y=b[k][1]; vector<int>X,Y; G h=a; for(auto&g:b){bool px=g[0]==x||g[1]==x,py=g[0]==y||g[1]==y; if(px&&py)continue; if(px)X.push_back(g[0]==x?g[1]:g[0]);else if(py)Y.push_back(g[0]==y?g[1]:g[0]);else h.push_back({g[0]+n,g[1]+n});}
  if(rnd(2))swap(X[0],X[1]); if(rnd(2))swap(Y[0],Y[1]);
  h.push_back({e[0],X[0]+n});h.push_back({e[1],X[1]+n});h.push_back({f[0],Y[0]+n});h.push_back({f[1],Y[1]+n}); return relabel(h);} }
// decomposability: returns "" if none
string dec(const G&g){int n=NN(g),m=g.size(); vector<int>dg(n);for(auto&e:g){dg[e[0]]++;dg[e[1]]++;}
 vector<vector<array<int,2>>> A(n); for(int i=0;i<m;i++){A[g[i][0]].push_back({g[i][1],i});A[g[i][1]].push_back({g[i][0],i});}
 for(int p=0;p<m;p++)for(int q=p;q<m;q++){ // bridges of g-p-q
  vector<int>tin(n,-1),low(n),sz(n),d3(n); int T=0; string bad; int tot2=0; for(int v=0;v<n;v++)tot2+=dg[v]==2; int root=0;
  function<void(int,int)> f=[&](int v,int pe){tin[v]=low[v]=T++;sz[v]=1;d3[v]=dg[v]==2; for(auto&a:A[v]){int w=a[0],i=a[1]; if(i==pe||i==p||i==q)continue; if(tin[w]>=0){low[v]=min(low[v],tin[w]);continue;} f(w,i); low[v]=min(low[v],low[w]);sz[v]+=sz[w];d3[v]+=d3[w];
    if(low[w]>tin[v]&&i>q){ int s=sz[w],t=d3[w]; if(p==q){ if(s>1&&n-s>1)bad="H"; } else { if((s>1&&t==0)||(n-s>1&&tot2-t==0))bad="M"; } } } };
  f(root,-1); if(T<n){ if(p==q)return "B"; /* {p,q} is 2-cut*/ if(T>1&&n-T>1)return "H"; continue;} if(bad!="")return bad; }
 return "";}
int main(int c,char**v){int seed=atoi(v[1]);R.seed(seed);double tl=atof(v[2]); int mx=atoi(v[3]); auto t0=chrono::steady_clock::now();
 G P;for(int i=0;i<5;i++){P.push_back({i,(i+1)%5});P.push_back({i,i+5});P.push_back({5+i,5+(i+2)%5});}
 auto J=[&](int k){G g;for(int i=0;i<k;i++){for(int t=1;t<4;t++)g.push_back({4*i,4*i+t}); int j=(i+1)%k; g.push_back({4*i+1,4*j+1}); if(j){g.push_back({4*i+2,4*j+2});g.push_back({4*i+3,4*j+3});}else{g.push_back({4*i+2,3});g.push_back({4*i+3,2});}}return g;};
 vector<G> B{P,P,P,J(5),J(7)}; for(auto&g:B)assert(!col(g)); map<array<int,3>,long> cnt; long it=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){ it++;
  G s=B[rnd(5)]; int r=1+rnd(5); while(r--){G b=B[rnd(5)]; if(NN(s)+NN(b)-2>mx)continue; s=rnd(2)?dot(s,b):dot(b,s);} 
  for(int rep=0;rep<4;rep++){ G g=s; shuffle(g.begin(),g.end(),R); 
   // optionally bias: test edges in random order, once needed always needed
   // first pass: only deletions leaving minimum degree 2 (favours even order), second pass: all
   {int nn=NN(g);vector<int>dd(nn);for(auto&e:g){dd[e[0]]++;dd[e[1]]++;} for(size_t i=0;i<g.size();){auto e=g[i];if(dd[e[0]]<3||dd[e[1]]<3){i++;continue;}G h=g;h.erase(h.begin()+i);if(!col(h)){g=h;dd[e[0]]--;dd[e[1]]--;}else i++;}}
   for(size_t i=0;i<g.size();){G h=g;h.erase(h.begin()+i); if(!col(h))g=h;else i++;}
   g=relabel(g); int n=NN(g); vector<int>dg(n);for(auto&e:g){dg[e[0]]++;dg[e[1]]++;} int d2=0;for(int x:dg)d2+=x==2; string q=d2==1?"triv":dec(g); int code=q==""?0:q=="triv"?1:q=="H"?2:q=="M"?3:4; cnt[{code,n,d2}]++;
   if(code==0&&n%2==0){printf("FOUND n=%d d2=%d:",n,d2);for(auto&e:g)printf(" %d-%d",e[0],e[1]);puts("");fflush(stdout);} } }
 printf("iters %ld nodes %ld\n",it,nodes); long ev=0;for(auto&k:cnt)if(k.first[1]%2==0)ev+=k.second;printf("even-order critical graphs %ld\n",ev);for(auto&k:cnt)if(k.first[0]==0)printf("nondec n=%d d2=%d : %ld\n",k.first[1],k.first[2],k.second); map<int,long>t;for(auto&k:cnt)t[k.first[0]]+=k.second; for(auto&k:t)printf("code %d %ld\n",k.first,k.second);}
