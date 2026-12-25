// randomized minor reduction of large 4-connected nonhamiltonian graphs (n<=64). args: file seed tries
#include "g.h"
struct B{int n;u64 a[64];int deg(int i)const{return __builtin_popcountll(a[i]);}bool has(int i,int j)const{return a[i]>>j&1;}void add(int i,int j){a[i]|=1ull<<j;a[j]|=1ull<<i;}void del(int i,int j){a[i]&=~(1ull<<j);a[j]&=~(1ull<<i);}int m()const{int s=0;for(int i=0;i<n;i++)s+=deg(i);return s/2;}};
bool con(const B&g,u64 rest){u64 seen=rest&-rest,f=seen;while(f){int v=__builtin_ctzll(f);f&=f-1;u64 nw=g.a[v]&rest&~seen;seen|=nw;f|=nw;}return seen==rest;}
bool c4(const B&g){if(g.n<5)return 0;for(int i=0;i<g.n;i++)if(g.deg(i)<4)return 0;u64 all=g.n==64?~0ull:(1ull<<g.n)-1;for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)for(int k=j+1;k<g.n;k++)if(!con(g,all&~(1ull<<i|1ull<<j|1ull<<k)))return 0;return 1;}
// ham backtracking. returns 1 ham,0 not,-1 budget
struct St{u64 al[64],rq[64];int8_t end[64];int cnt;};
long nodes;int N;
bool req(St&s,int u,int v,vector<int>&q);
bool delE(St&s,int u,int v,vector<int>&q){if(!(s.al[u]>>v&1))return true;if(s.rq[u]>>v&1)return false;s.al[u]&=~(1ull<<v);s.al[v]&=~(1ull<<u);q.push_back(u);q.push_back(v);return true;}
bool req(St&s,int u,int v,vector<int>&q){if(s.rq[u]>>v&1)return true;if(!(s.al[u]>>v&1))return false;
 if(__builtin_popcountll(s.rq[u])>=2||__builtin_popcountll(s.rq[v])>=2)return false;
 int eu=s.end[u],ev=s.end[v];if(eu==v&&s.cnt!=N-1)return false;
 s.rq[u]|=1ull<<v;s.rq[v]|=1ull<<u;s.cnt++;q.push_back(u);q.push_back(v);
 if(eu==v)return true;s.end[eu]=ev;s.end[ev]=eu;
 if(s.cnt<N-1&&(s.al[eu]>>ev&1)&&!(s.rq[eu]>>ev&1))return delE(s,eu,ev,q);return true;}
bool prop(St&s,vector<int>&q){while(!q.empty()){int v=q.back();q.pop_back();int a=__builtin_popcountll(s.al[v]),r=__builtin_popcountll(s.rq[v]);if(a<2)return false;
  if(r==2&&a>2){for(u64 t=s.al[v]&~s.rq[v];t;t&=t-1)if(!delE(s,v,__builtin_ctzll(t),q))return false;}
  else if(a==2&&r<2){for(u64 t=s.al[v]&~s.rq[v];t;t&=t-1)if(!req(s,v,__builtin_ctzll(t),q))return false;}}return true;}
bool conS(const St&s){ // connectivity + articulation-free check of allowed graph, and tough-ish check
 int disc[64],low[64],T=0;bool bad=false;memset(disc,-1,sizeof disc);function<void(int,int)>d=[&](int v,int p){disc[v]=low[v]=T++;int ch=0;for(u64 t=s.al[v];t&&!bad;t&=t-1){int w=__builtin_ctzll(t);if(w==p)continue;if(disc[w]>=0)low[v]=min(low[v],disc[w]);else{ch++;d(w,v);low[v]=min(low[v],low[w]);if(p>=0&&low[w]>=disc[v])bad=true;}}if(p<0&&ch>1)bad=true;};d(0,-1);return !bad&&T==N;}
int rec(St&s,long budget){if(s.cnt==N)return 1;if(++nodes>budget)return -1;if(!conS(s))return 0;
 int bv=-1,bs=1e9;for(int v=0;v<N;v++){int r=__builtin_popcountll(s.rq[v]);if(r==2)continue;int a=__builtin_popcountll(s.al[v]);int sc=a*2-3*r;if(sc<bs)bs=sc,bv=v;}
 if(bv<0)return 0;u64 c=s.al[bv]&~s.rq[bv];int w=-1,bb=99;for(u64 t=c;t;t&=t-1){int x=__builtin_ctzll(t);int a=__builtin_popcountll(s.al[x])*2-3*__builtin_popcountll(s.rq[x]);if(a<bb)bb=a,w=x;}
 {St z=s;vector<int>q;if(req(z,bv,w,q)&&prop(z,q)){int r=rec(z,budget);if(r)return r;}}
 {St z=s;vector<int>q;if(delE(z,bv,w,q)&&prop(z,q)){int r=rec(z,budget);if(r)return r;}}return 0;}
int H(const B&g,long budget=300000){if(g.n<=16){G h;h.n=g.n;memset(h.a,0,sizeof h.a);for(int i=0;i<g.n;i++)h.a[i]=g.a[i];return ham(h);}
 N=g.n;St s;memset(&s,0,sizeof s);for(int i=0;i<N;i++){s.al[i]=g.a[i];s.end[i]=i;}nodes=0;vector<int>q;for(int i=0;i<N;i++)q.push_back(i);if(!prop(s,q))return 0;return rec(s,budget);}
B contr(const B&g,int i,int j){if(i>j)swap(i,j);B h=g;h.a[i]|=h.a[j];for(int v=0;v<g.n;v++)if(h.a[j]>>v&1)h.a[v]|=1ull<<i;h.a[i]&=~(1ull<<i|1ull<<j);u64 lo=(1ull<<j)-1;B r;memset(r.a,0,sizeof r.a);r.n=g.n-1;for(int v=0,w=0;v<g.n;v++)if(v!=j)r.a[w++]=(h.a[v]&lo)|((h.a[v]>>1)&~lo);return r;}
mt19937 R;
vector<pair<int,int>> edges(const B&g){vector<pair<int,int>>E;for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(g.has(i,j))E.push_back({i,j});shuffle(E.begin(),E.end(),R);return E;}
string g6b(const B&g){string s;s+=char(63+g.n);int b=0,c=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){c=c*2+g.has(i,j);if(++b==6){s+=char(63+c);b=c=0;}}if(b)s+=char(63+(c<<(6-b)));return s;}
B rd(const string&s){B g;int p=0;g.n=s[p++]-63;memset(g.a,0,sizeof g.a);int b=0,c=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){if(!b){c=s[p++]-63;b=6;}b--;if(c>>b&1)g.add(i,j);}return g;}
B reduce(B g,int deep,bool verb){for(;;){bool ch=false;
  for(auto e:edges(g)){if(g.deg(e.first)>4&&g.deg(e.second)>4){B h=g;h.del(e.first,e.second);if(c4(h)){g=h;ch=true;}}}
  for(auto e:edges(g)){B h=contr(g,e.first,e.second);if(h.n<9||!c4(h))continue;if(H(h)==0){g=h;ch=true;break;}}
  if(ch){if(verb)fprintf(stderr,"n=%d m=%d\n",g.n,g.m());continue;}
  // deep: random multi contraction then deletions
  for(int t=0;t<deep&&!ch;t++){B h=g;int c=1+R()%4;for(int i=0;i<c&&h.n>9;i++){auto E=edges(h);h=contr(h,E[0].first,E[0].second);}
    if(!c4(h))continue;for(auto e:edges(h))if(h.deg(e.first)>4&&h.deg(e.second)>4){B k=h;k.del(e.first,e.second);if(c4(k))h=k;}
    if(H(h)==0){g=h;ch=true;}}
  if(!ch)return g;}}
int main(int c,char**v){R.seed(atoi(v[2]));int tr=atoi(v[3]);int deep=c>4?atoi(v[4]):3000;ifstream f(v[1]);string s;map<string,int>cnt;while(getline(f,s)){B g=rd(s);bool k=c4(g);int h=H(g,50000000);if(!k||h!=0){fprintf(stderr,"skip c4=%d ham=%d nodes=%ld\n",k,h,nodes);continue;}
  for(int t=0;t<tr;t++){B r=reduce(g,deep,false);G q;q.n=r.n;memset(q.a,0,sizeof q.a);if(r.n<32)for(int i=0;i<r.n;i++)q.a[i]=r.a[i];bool cf=r.n<32&&conform(q);printf("%s n=%d m=%d conform=%d\n",g6b(r).c_str(),r.n,r.m(),cf);fflush(stdout);}}}
