// Exhaustive search, reflection by reflection, for a counterexample to br(A) subset cl(A)
// in a Coxeter group with m_ij in {2,3,infinity} (integral symmetric form, B_ii=2, B_ij in {0,-1,-2}).
// x in W is stored as mu = x^{-1} rho, i.e. v = rho - mu in the root lattice.
// x -> x t_alpha is length increasing iff <mu,alpha> > 0.
// For each root beta we walk DOWN from t_beta to 1, keeping the closure (inside a pool of roots
// of height <= H) of the reflections used, and prune once beta is in the closure.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> V;
int n; int G[6][6]; vector<V> R; map<V,int> id; 
int dot(const V&a,const V&b){int s=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)s+=a[i]*G[i][j]*b[j];return s;}
int ht(const V&a){int s=0;for(int x:a)s+=x;return s;}
typedef bitset<1024> B; int N; unordered_map<int,B> pc;
B& cone(int a,int b){ if(a>b)swap(a,b); auto it=pc.find(a*N+b); if(it!=pc.end())return it->second;
  B r; const V&x=R[a],&y=R[b]; int p=-1,q=-1; ll d=0; for(int i=0;i<n&&!d;i++)for(int j=0;j<i;j++){d=(ll)x[i]*y[j]-(ll)x[j]*y[i]; if(d){p=i;q=j;break;}}
  for(int k=0;k<N;k++){const V&z=R[k]; ll u=(ll)z[p]*y[q]-(ll)z[q]*y[p],w=(ll)x[p]*z[q]-(ll)x[q]*z[p],e=d; if(e<0){e=-e;u=-u;w=-w;}
    if(u<0||w<0)continue; bool ok=true; for(int i=0;i<n&&ok;i++) ok=(e*z[i]==u*x[i]+w*y[i]); if(ok) r[k]=1;}
  return pc[a*N+b]=r; }
B addcl(B A,int a){ vector<int> st={a}; B P; P[a]=1; // P pending
  while(P.any()){ int c=P._Find_first(); P[c]=0; if(A[c])continue; B nw; for(int b=A._Find_first();b<1024;b=A._Find_next(b)) nw|=cone(b,c); A[c]=1; P|=nw&~A; }
  return A; }
bool POS=getenv("POS")!=nullptr; // POS=1: only sets with pairwise products >= 0 (then the closure in the pool is exact)
int tgt; ll cnt,lim; vector<int> path; set<pair<V,string>> seen; bool found; 
struct H{size_t operator()(const pair<V,B>&p)const{size_t h=hash<B>()(p.second);for(int x:p.first)h=h*1000003+x;return h;}};
unordered_set<pair<V,B>,H> vis; map<V,vector<int>> inv;
vector<int>& down(const V&v){auto it=inv.find(v);if(it!=inv.end())return it->second;vector<int> r;for(int k=0;k<N;k++) if(ht(R[k])-dot(v,R[k])<0) r.push_back(k); return inv[v]=r;}
void dfs(const V&v,const B&A){ if(found||cnt>lim)return; bool z=true;for(int x:v)z&=!x; if(z){found=true;return;}
  if(!vis.insert({v,A}).second)return; cnt++;
  for(int k:down(v)){ B C=A[k]?A:addcl(A,k); if(C[tgt])continue; if(POS){bool bad=false; for(int j=C._Find_first();j<1024&&!bad;j=C._Find_next(j)) bad=dot(R[j],R[k])<0; if(bad)continue;} int c=ht(R[k])-dot(v,R[k]); V w=v;for(int i=0;i<n;i++)w[i]+=c*R[k][i]; path.push_back(k); dfs(w,C); if(found||cnt>lim)return; path.pop_back(); } }
int main(int c,char**a){ n=atoi(a[1]); int p=2; for(int i=0;i<n;i++)for(int j=0;j<i;j++)G[i][j]=G[j][i]=-atoi(a[p++]); for(int i=0;i<n;i++)G[i][i]=2; int Hm=atoi(a[p++]),Hb=atoi(a[p++]); lim=atoll(a[p++]);
  set<V> S; vector<V> st; for(int i=0;i<n;i++){V e(n);e[i]=1;S.insert(e);st.push_back(e);} while(st.size()){V r=st.back();st.pop_back();for(int i=0;i<n;i++){V e(n);e[i]=1;V q=r;q[i]-=dot(e,r);if(q[i]<0||ht(q)>Hm)continue;if(S.insert(q).second)st.push_back(q);}}
  R.assign(S.begin(),S.end()); sort(R.begin(),R.end(),[](const V&x,const V&y){int p=ht(x),q=ht(y);return p!=q?p<q:x<y;}); N=R.size(); if(N>1024){printf("pool %d too large\n",N);return 1;} printf("pool %d\n",N);
  for(tgt=0;tgt<N&&ht(R[tgt])<=Hb;tgt++){ vis.clear();inv.clear();path.clear();found=false;cnt=0; V v=R[tgt]; int h=ht(v); for(int&x:v)x*=h; int len=down(v).size(); dfs(v,B());
    printf("beta"); for(int x:R[tgt])printf(" %d",x); printf(" len %d states %lld %s\n",len,cnt,found?"FOUND":cnt>lim?"LIMIT":"ok"); if(found){for(int i=path.size()-1;i>=0;i--){printf("  t:");for(int x:R[path[i]])printf(" %d",x);puts("");}} fflush(stdout);} }
