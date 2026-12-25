// exact multiplicity of S^lam in W_m (m=4,N=10): rank of rho_lam(F) mod P, F(g)=<g e_p,e_p><g e_q,e_q>
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull;
const ll P=2147483629LL; const int m=4,N=10,K=6; // table over S_6
ll pw(ll a,ll e){a%=P;if(a<0)a+=P;ll r=1;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
int Nn(int k){return k*(k+1)/2;}
typedef vector<int> V;
struct Poly{unordered_map<unsigned,int> M; vector<pair<V,int>> L;
 static unsigned key(const V&r){unsigned k=0;for(int x:r)k=k*4+(x-1);return k;}
 void build(bool q){ vector<V> cols(m+1); V r(N); for(int i=1;i<=m;i++)for(int j=1;j<=m+1-i;j++){int x=Nn(m-i)+(q?m+1-i-j:j-1);cols[j].push_back(x);r[x]=i;}
  function<void(int,V,int)> rec=[&](int c,V cur,int s){ if(c>m){M[key(cur)]=s;L.push_back({cur,s});return;}
   V id(cols[c].size());iota(id.begin(),id.end(),0); do{int inv=0;for(size_t a=0;a<id.size();a++)for(size_t b=a+1;b<id.size();b++)inv+=id[a]>id[b];
    V n=cur;for(size_t a=0;a<id.size();a++)n[cols[c][id[a]]]=r[cols[c][a]];rec(c+1,n,inv%2?-s:s);}while(next_permutation(id.begin(),id.end()));};
  rec(1,r,1);}
 int coef(const int*g){int s=0;for(auto&t:L){unsigned k=0; int rr[N];for(int x=0;x<N;x++)rr[g[x]]=t.first[x];for(int x=0;x<N;x++)k=k*4+(rr[x]-1);auto it=M.find(k);if(it!=M.end())s+=t.second*it->second;}return s;}
};
int main(int c,char**v){ // args: number of random vectors R; lam lists on stdin with g
 Poly A,B;A.build(0);B.build(1);
 // cosets: g = c * h, h in S_6 (acting on positions 0..5), c = coset reps: increasing on 0..5
 vector<V> hs;{V h(K);iota(h.begin(),h.end(),0);do hs.push_back(h);while(next_permutation(h.begin(),h.end()));}
 vector<V> cs;{V g(N);iota(g.begin(),g.end(),0);do{ bool ok=1;for(int i=0;i+1<K;i++)if(g[i]>g[i+1])ok=0;if(ok)cs.push_back(g);}while(next_permutation(g.begin(),g.end()));}
 fprintf(stderr,"%zu %zu\n",hs.size(),cs.size());
 vector<vector<pair<int,int>>> F(cs.size()); ll nz=0;
 #pragma omp parallel for reduction(+:nz) num_threads(2)
 for(size_t i=0;i<cs.size();i++)for(size_t j=0;j<hs.size();j++){int g[N];for(int x=0;x<N;x++)g[x]=x<K?cs[i][hs[j][x]]:cs[i][x];int a=A.coef(g);if(!a)continue;int b=B.coef(g);if(b){F[i].push_back({(int)j,a*b});nz++;}}
 fprintf(stderr,"support %lld\n",nz);
 string line; while(getline(cin,line)){ stringstream ss(line);int gg;ss>>gg;V lam;int x;while(ss>>x)lam.push_back(x);
  vector<V> T;function<void(V,V)> rec=[&](V sh,V t){if((int)t.size()==N){T.push_back(t);return;}for(size_t i=0;i<lam.size();i++)if(sh[i]<lam[i]&&(i==0||sh[i-1]>sh[i])){V s2=sh,t2=t;s2[i]++;t2.push_back(i);rec(s2,t2);}};rec(V(lam.size(),0),{});
  map<V,int> ix;for(size_t i=0;i<T.size();i++)ix[T[i]]=i; int d=T.size();
  // seminormal: s_k t = 1/d t + (1+1/d) t' (d>0 or <0) ; check: product (1+1/d)(1-1/d)=1-1/d^2 OK
  struct Gn{V to;vector<ll> a,b;};vector<Gn> S(N-1);
  for(int k=0;k<N-1;k++){S[k].to.resize(d);S[k].a.resize(d);S[k].b.resize(d);for(int i=0;i<d;i++){auto ct=[&](int q){int cc=0;for(int z=0;z<q;z++)cc+=T[i][z]==T[i][q];return cc-T[i][q];};int D=ct(k+1)-ct(k);ll inv=pw(D,P-2);S[k].a[i]=inv;V u=T[i];swap(u[k],u[k+1]);auto it=ix.find(u);if(it!=ix.end()&&u!=T[i]){S[k].to[i]=it->second;S[k].b[i]=(1+inv)%P;}else{S[k].to[i]=i;S[k].b[i]=0;}}}
  int R=min(d,gg+3); typedef vector<ll> Vec; // d*R row major by tableau
  auto app=[&](int k,const Vec&v){Vec o(d*R,0);for(int i=0;i<d;i++){ll a=S[k].a[i],b=S[k].b[i];int t=S[k].to[i];for(int r=0;r<R;r++){o[i*R+r]=(o[i*R+r]+a*v[i*R+r])%P;if(b)o[t*R+r]=(o[t*R+r]+b*v[i*R+r])%P;}}return o;};
  auto act=[&](V g,Vec v){ // rho(g)v ; g*s_i1*..*s_ik=1 => g = s_ik...s_i1, apply s_i1 first
    bool done=false;while(!done){done=true;for(int i=0;i+1<(int)g.size();i++)if(g[i]>g[i+1]){swap(g[i],g[i+1]);v=app(i,v);done=false;}}return v;};
  mt19937_64 rng(5);Vec v0(d*R);for(auto&x:v0)x=rng()%P;
  vector<Vec> tab(hs.size());
  #pragma omp parallel for num_threads(2)
  for(size_t j=0;j<hs.size();j++)tab[j]=act(hs[j],v0);
  Vec tot(d*R,0);
  #pragma omp parallel num_threads(2)
  {Vec loc(d*R,0);
  #pragma omp for schedule(dynamic,16)
  for(size_t i=0;i<cs.size();i++){if(F[i].empty())continue;Vec s(d*R,0);for(auto&pr:F[i]){const Vec&t=tab[pr.first];ll q=pr.second;for(int z=0;z<d*R;z++)s[z]+=q*t[z]; }
   // |q|<=288*288, t<2^31, up to 720 terms : <2^57 ok
   for(auto&z:s){z%=P;if(z<0)z+=P;} s=act(cs[i],s);for(int z=0;z<d*R;z++)loc[z]=(loc[z]+s[z])%P;}
  #pragma omp critical
  for(int z=0;z<d*R;z++)tot[z]=(tot[z]+loc[z])%P;}
  int rk=0;vector<char> used(d,0);for(int c2=0;c2<R;c2++){int pi=-1;for(int i=0;i<d;i++)if(!used[i]&&tot[i*R+c2]){pi=i;break;}if(pi<0)continue;used[pi]=1;rk++;ll iv=pw(tot[pi*R+c2],P-2);for(int i=0;i<d;i++)if(!used[i]&&tot[i*R+c2]){ll f=tot[i*R+c2]*iv%P;for(int r=c2;r<R;r++)tot[i*R+r]=(tot[i*R+r]+(P-f)*tot[pi*R+r])%P;}}
  printf("lam");for(int x:lam)printf(" %d",x);printf(" dim %d w %d g %d%s\n",d,rk,gg,rk<gg?"  <<<":"");fflush(stdout);}
}
