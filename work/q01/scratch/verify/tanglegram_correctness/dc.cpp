// Exact, hash-free: tanglegrams of size n = double cosets Aut(L)\S_n/Aut(R) over ordered shape pairs.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef vector<int> V;
struct Shape{int a,b,n;};                       // children (global ids), a>=b ; leaf id 0
vector<Shape> S; vector<V> by(12); map<pair<int,int>,int> id; vector<int> loc;
// canonicalise tree given as shape + leaf deleted: returns shape id and order of old positions
pair<int,V> del(int s,int i){ // remove leaf at position i
  int a=S[s].a,b=S[s].b,na=S[a].n,n=S[s].n; pair<int,V> A,B;
  auto full=[&](int t){V v(S[t].n);iota(v.begin(),v.end(),0);return make_pair(t,v);};
  if(i<na){ if(na==1){auto r=full(b);for(int&x:r.second)x+=1;return r;} A=del(a,i);B=full(b);}
  else { if(n-na==1) return full(a); A=full(a);B=del(b,i-na);}
  for(int&x:B.second)x+=na;
  if(A.first<B.first)swap(A,B);
  V v=A.second;v.insert(v.end(),B.second.begin(),B.second.end());
  return {id.at({A.first,B.first}),v};}
void gens(int s,int off,int N,vector<V>&g){ if(!s)return; int a=S[s].a,b=S[s].b,m=S[a].n;
  if(a==b){V p(N);iota(p.begin(),p.end(),0);for(int i=0;i<m;i++)swap(p[off+i],p[off+m+i]);g.push_back(p);}
  gens(a,off,N,g);gens(b,off+m,N,g);}
u32 F[12];
template<class P> u32 rk(const P&p,int n){u32 r=0,used=0;for(int i=0;i<n;i++){int x=p[i];r=r*(n-i)+(x-__builtin_popcount(used&((1u<<x)-1)));used|=1u<<x;}return r;}
void unrk(u32 r,int n,int*p){int c[12];for(int i=n-1;i>=0;i--){c[i]=r%(n-i);r/=(n-i);}
  uint64_t l=0xBA9876543210ull;for(int i=0;i<n;i++){int k=c[i]*4;p[i]=l>>k&15;l=(l&((1ull<<k)-1))|((l>>(k+4))<<k);}}
int main(int c,char**v){int M=atoi(v[1]);F[0]=1;for(int i=1;i<12;i++)F[i]=F[i-1]*i;
  S.push_back({-1,-1,1});by[1]={0};loc={0};
  for(int n=2;n<=M;n++)for(int a=1;a<n;a++)for(int x:by[a])for(int y:by[n-a])if(x>=y){id[{x,y}]=S.size();loc.push_back(by[n].size());by[n].push_back(S.size());S.push_back({x,y,n});}
  vector<u32> prev(1,0); // size-1 table
  for(int n=2;n<=M;n++){int K=by[n].size(),K1=by[n-1].size();bool last=n==M;
    vector<u32> cur; if(!last)cur.resize((size_t)K*K*F[n]);
    vector<array<u32,9>> D; vector<array<u32,3>> R; if(n==9){D.reserve(13400000);R.reserve(13400000);}
    vector<vector<pair<int,V>>> dl(K,vector<pair<int,V>>(n)); vector<vector<V>> G(K);
    for(int s=0;s<K;s++){gens(by[n][s],0,n,G[s]);for(int i=0;i<n;i++){auto d=del(by[n][s],i);V m(n,-1);for(int j=0;j<n-1;j++)m[d.second[j]]=j;dl[s][i]={loc[d.first],m};}}
    vector<u32> t(F[n]),st; u32 cls=0;
    for(int s=0;s<K;s++)for(int r=0;r<K;r++){fill(t.begin(),t.end(),~0u);
      for(u32 x=0;x<F[n];x++)if(t[x]==~0u){t[x]=cls;st={x};int p[12],q[12];
        while(st.size()){u32 y=st.back();st.pop_back();unrk(y,n,p);
          auto go=[&]{u32 z=rk(q,n);if(t[z]==~0u){t[z]=cls;st.push_back(z);}};
          for(auto&g:G[s]){for(int i=0;i<n;i++)q[i]=p[g[i]];go();}
          for(auto&g:G[r]){for(int i=0;i<n;i++)q[i]=g[p[i]];go();}}
        unrk(x,n,p);array<u32,9> d;d.fill(0);
        for(int i=0;i<n;i++){auto&A=dl[s][i];auto&B=dl[r][p[i]];for(int j=0;j<n;j++)if(j!=i)q[A.second[j]]=B.second[p[j]];
          d[i]=prev[((size_t)A.first*K1+B.first)*F[n-1]+rk(q,n-1)];}
        sort(d.begin(),d.begin()+n);D.push_back(d);R.push_back({(u32)s,(u32)r,x});cls++;}
      if(!last)copy(t.begin(),t.end(),cur.begin()+((size_t)s*K+r)*F[n]);}
    vector<u32> ix(cls);iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.end(),[&](u32 a,u32 b){return D[a]<D[b];});
    map<int,int> gs;for(size_t i=0;i<cls;){size_t j=i;while(j<cls&&D[ix[j]]==D[ix[i]])j++;if(j-i>1)gs[j-i]++;i=j;}
    printf("n=%d shapes=%d classes=%u shared-deck groups:",n,K,cls);if(gs.empty())printf(" none");for(auto&g:gs)printf(" size%d x%d",g.first,g.second);puts("");fflush(stdout);
    prev.swap(cur);}
}
