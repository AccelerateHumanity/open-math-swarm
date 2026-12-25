// Exhaustive test: do non-isomorphic size-n tanglegrams share a multideck?
// usage: tg N THREADS OUTDIR
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t u64; typedef uint8_t u8;
static inline u64 mx(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static inline u64 H2(u64 a,u64 b){return mx(a*0x9E3779B97F4A7C15ULL+mx(b+0x1234567));}
static inline u64 S2(u64 a,u64 b){return mx(mx(a)+mx(b)+77);}
// tree on leaves 0..n-1: internal nodes n..2n-2; ch[i][0..1] children of node n+i; topologically stored: root index r; order via recursion-free: we keep a preorder list
struct Tree{ u8 c[12][2]; u8 root; };
struct T2{ Tree t[2]; };
int order_(const Tree&t,int n,u8*o){int k=0;u8 st[24];int s=0;if(t.root<n)return 0;st[s++]=t.root;while(s){int v=st[--s];o[k++]=v;for(int j=0;j<2;j++){int w=t.c[v-n][j];if(w>=n)st[s++]=w;}}return k;}
u64 refine(const T2&T,int n,u64*col){ // refines leaf colours in place
  u8 o[2][12];int k[2];for(int s=0;s<2;s++)k[s]=order_(T.t[s],n,o[s]);
  u64 h=0;
  for(int r=0;r<3;r++){u64 u[2][24],d[2][24];
    for(int s=0;s<2;s++){const Tree&t=T.t[s];for(int i=0;i<n;i++)d[s][i]=col[i];
      for(int i=k[s]-1;i>=0;i--){int v=o[s][i];d[s][v]=S2(d[s][t.c[v-n][0]],d[s][t.c[v-n][1]]);}
      u[s][t.root]=5+s;
      for(int i=0;i<k[s];i++){int v=o[s][i],a=t.c[v-n][0],b=t.c[v-n][1];u[s][a]=H2(u[s][v],d[s][b]);u[s][b]=H2(u[s][v],d[s][a]);}}
    h=H2(d[0][T.t[0].root],d[1][T.t[1].root]);
    for(int i=0;i<n;i++)col[i]=H2(H2(u[0][i],u[1][i]),col[i]);
  }
  return h;}
// complete isomorphism hash: individualise-and-refine until all leaf colours differ (then the coloured pair of trees fixes T)
u64 full(const T2&T,int n,u64*col){
  u64 h=refine(T,n,col); u64 best=0;bool dup=false;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(col[i]==col[j]&&(!dup||col[i]<best)){best=col[i];dup=true;}
  if(!dup)return h;
  u64 s=0;for(int i=0;i<n;i++)if(col[i]==best){u64 c[12];memcpy(c,col,8*n);c[i]=H2(col[i],999);s+=mx(full(T,n,c));}
  return H2(h,s);}
u64 hashT(const T2&T,int n,u64*col){for(int i=0;i<n;i++)col[i]=1;u64 c[12];u64 h=refine(T,n,col);memcpy(c,col,8*n);return H2(h,full(T,n,c));}
Tree del(const Tree&t,int n,int x){ // delete leaf x, relabel leaf n-1 -> x
  int par=-1,gp=-1; for(int i=0;i<n-1;i++)for(int j=0;j<2;j++)if(t.c[i][j]==x)par=i;
  int sib=t.c[par][0]==x?t.c[par][1]:t.c[par][0];
  Tree r; 
  // new ids: leaf l: (l==n-1? x : l); internal old n+i -> n-1 + (i<par? i: i-1) 
  auto id=[&](int v)->u8{ if(v<n)return v==n-1?x:v; int i=v-n; return n-1+(i<par?i:i-1);};
  for(int i=0;i<n-1;i++)if(i!=par){int q=i<par?i:i-1;for(int j=0;j<2;j++){int v=t.c[i][j];if(v==n+par)v=sib;r.c[q][j]=id(v);}}
  r.root=id(t.root==n+par?sib:t.root); return r;}
Tree add(const Tree&t,int n,int e){ // t has n leaves; add leaf n above node e (0..2n-2). new ids: internal n+i->n+1+i; new internal = (n+1)+(n-1)
  Tree r;auto id=[&](int v)->u8{return v<n?v:v+1;};int nw=2*n;
  for(int i=0;i<n-1;i++)for(int j=0;j<2;j++){int v=t.c[i][j];r.c[i][j]=v==e?nw:id(v);}
  r.c[n-1][0]=n;r.c[n-1][1]=id(e);r.root=t.root==e?nw:id(t.root);return r;}
string nwk(const Tree&t,int n,int v){if(v<n)return to_string(v);return "("+nwk(t,n,t.c[v-n][0])+","+nwk(t,n,t.c[v-n][1])+")";}
u64 deckh(const T2&T,int n){u64 s=0,c[12];for(int x=0;x<n;x++){T2 D;for(int k=0;k<2;k++)D.t[k]=del(T.t[k],n,x);s+=mx(hashT(D,n-1,c)^0xabcdef);}return s;}
int main(int ac,char**av){int N=atoi(av[1]),TH=atoi(av[2]);string dir=av[3];
  vector<T2> cur(1);cur[0].t[0].root=cur[0].t[1].root=0;
  for(int n=1;n<N;n++){int m=n+1;
    const int P=64; struct Rec{u64 dk,is;};
    bool disk=m>=10; // size 10: only (deck,iso) pairs are kept, in partition files
    vector<FILE*> f(P,nullptr); vector<mutex> mu(P); if(disk)for(int i=0;i<P;i++)f[i]=fopen((dir+"/p"+to_string(i)).c_str(),"w+b");
    vector<vector<pair<u64,T2>>> loc(TH); atomic<size_t> nx(0),emitted(0);
    auto work=[&](int th){vector<vector<Rec>> buf(P);unordered_set<u64> seen;size_t em=0;
      auto fl=[&](int p){lock_guard<mutex>g(mu[p]);if(fwrite(buf[p].data(),16,buf[p].size(),f[p])!=buf[p].size())abort();buf[p].clear();};
      while(1){size_t i=nx.fetch_add(64);if(i>=cur.size())break;
      for(size_t q=i;q<min(cur.size(),i+64);q++){seen.clear();
       for(int a=0;a<2*n-1;a++){Tree A=add(cur[q].t[0],n,a);for(int b=0;b<2*n-1;b++){T2 X;X.t[0]=A;X.t[1]=add(cur[q].t[1],n,b);u64 c[12];u64 h=hashT(X,m,c);
        bool ok=true;for(int j=0;j<n;j++)if(c[j]>c[n]){ok=false;break;} if(!ok||!seen.insert(h).second)continue;
        em++;
        if(!disk)loc[th].push_back({h,X}); else{u64 d=deckh(X,m);int p=d>>58;buf[p].push_back({d,h});if(buf[p].size()>=4096)fl(p);}
       }}}}
      if(disk)for(int p=0;p<P;p++)fl(p); emitted+=em;};
    vector<thread> ts;for(int t=0;t<TH;t++)ts.emplace_back(work,t);for(auto&t:ts)t.join();
    if(!disk){vector<pair<u64,T2>> all;for(auto&l:loc){all.insert(all.end(),l.begin(),l.end());vector<pair<u64,T2>>().swap(l);}
      sort(all.begin(),all.end(),[](auto&a,auto&b){return a.first<b.first;});
      all.erase(unique(all.begin(),all.end(),[](auto&a,auto&b){return a.first==b.first;}),all.end());
      cur.clear();cur.shrink_to_fit();cur.reserve(all.size());for(auto&x:all)cur.push_back(x.second);vector<pair<u64,T2>>().swap(all);
      printf("n=%d emitted=%zu classes=%zu\n",m,(size_t)emitted,cur.size());fflush(stdout);
      if(m>=3){vector<pair<u64,uint32_t>> dk(cur.size());atomic<size_t> z(0);vector<thread> t2;for(int t=0;t<TH;t++)t2.emplace_back([&]{while(1){size_t i=z.fetch_add(256);if(i>=cur.size())break;for(size_t q=i;q<min(cur.size(),i+256);q++)dk[q]={deckh(cur[q],m),(uint32_t)q};}});for(auto&t:t2)t.join();
       sort(dk.begin(),dk.end());size_t col=0;for(size_t i=1;i<dk.size();i++)if(dk[i].first==dk[i-1].first){col++;if(col<=20){for(size_t q:{dk[i-1].second,dk[i].second})printf("  L=%s R=%s\n",nwk(cur[q].t[0],m,cur[q].t[0].root).c_str(),nwk(cur[q].t[1],m,cur[q].t[1].root).c_str());puts("  --");}}
       printf("n=%d extra classes sharing a multideck: %zu\n",m,col);fflush(stdout);}
    } else {size_t cls=0,col=0;for(int p=0;p<P;p++){size_t L=ftell(f[p])/16;rewind(f[p]);vector<Rec> v(L);if(fread(v.data(),16,L,f[p])!=L)abort();fclose(f[p]);remove((dir+"/p"+to_string(p)).c_str());
       sort(v.begin(),v.end(),[](auto&a,auto&b){return a.dk!=b.dk?a.dk<b.dk:a.is<b.is;});
       for(size_t i=0;i<L;i++){if(i&&v[i].dk==v[i-1].dk&&v[i].is==v[i-1].is)continue;cls++;if(i&&v[i].dk==v[i-1].dk){col++;printf("  deck %llx iso %llx %llx\n",(long long)v[i].dk,(long long)v[i-1].is,(long long)v[i].is);}}}
      printf("n=%d emitted=%zu classes=%zu extra classes sharing a multideck: %zu\n",m,(size_t)emitted,cls,col);return 0;}
  }}
