// Coinvariants of L_1=<D_1,D_2> on a tensor product of symmetric/exterior powers of M_mu = z^mu C[z], mod p.
// D_k v_a = (a+mu) v_{a+k}.  usage: hit maxdeg num den blocks...   (block  3 = S^3, -3 = Lambda^3); mu=num/den
// prints corank per degree, compared with a generic value of mu.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull;
const ll P=2147483629LL;
ll pw(ll a,ll e){a%=P;if(a<0)a+=P;ll r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
vector<int> B;int n; typedef vector<signed char> V;
vector<vector<V>> bas; vector<map<V,int>> idx;
void gen(int b,int pos,int rem,V&cur){ // blocks sorted nondecreasing inside block
  if(b==(int)B.size()){ if(rem==0) bas.back().push_back(cur); return;}
  int sz=abs(B[b]); bool sk=B[b]<0;
  if(pos==sz){gen(b+1,0,rem,cur);return;}
  int lo=pos?cur.back()+(sk?1:0):0;
  int left=sz-pos;
  for(int a=lo;(ll)a*left+(sk?left*(left-1)/2:0)<=rem;a++){cur.push_back(a);gen(b,pos+1,rem-a,cur);cur.pop_back();}
}
int norm(V&v){int s=1,o=0;for(int b:B){int sz=abs(b);
  for(int i=o;i<o+sz;i++)for(int j=i;j>o&&v[j-1]>v[j];j--){swap(v[j-1],v[j]);if(b<0)s=-s;}
  if(b<0)for(int i=o+1;i<o+sz;i++)if(v[i]==v[i-1])return 0; o+=sz;}return s;}
int corank(int d,ll mu,int target){
  int N=bas[d].size(); if(!N) return 0; vector<vector<pair<int,ll>>> piv(N); vector<ll> w(N,0); int rk=0;
  vector<pair<int,int>> src; for(int k=1;k<=2&&k<=d;k++)for(int i=0;i<(int)bas[d-k].size();i++)src.push_back({k,i});
  // natural order first
  for(auto&s:src){ int k=s.first; const V&u=bas[d-k][s.second]; int mn=N;
    for(int i=0;i<n;i++){V v=u;ll c=(u[i]+mu)%P;v[i]+=k;int sg=norm(v);if(!sg)continue;int j=idx[d][v];w[j]=(w[j]+(sg>0?c:P-c))%P;mn=min(mn,j);}
    for(int j=mn;j<N;j++){ if(!w[j])continue;
      if(piv[j].empty()){ ll iv=pw(w[j],P-2); auto&r=piv[j]; for(int t=j;t<N;t++)if(w[t]){r.push_back({t,w[t]*iv%P});w[t]=0;} rk++; break;}
      ll c=P-w[j]; for(auto&e:piv[j]) w[e.first]=(w[e.first]+c*e.second)%P; }
    if(N-rk==target) return target;
  } return N-rk;}
int main(int c,char**v){int md=atoi(v[1]);ll mu=(atoll(v[2])%P+P)%P*pw(atoll(v[3]),P-2)%P;
  for(int i=4;i<c;i++){B.push_back(atoi(v[i]));n+=abs(B.back());}
  // expected: prod_{i<=n}(1-t^i)/prod_blocks prod_{i<=|b|}(1-t^i) * t^{sum binom(|b|,2) for skew}
  vector<ll> h(md+1,0); int sh=0; for(int b:B)if(b<0)sh+=b*(b+1)/2; if(sh<=md)h[sh]=1;
  for(int i=1;i<=n;i++)for(int j=md;j>=i;j--)h[j]-=h[j-i];
  for(int b:B)for(int i=1;i<=abs(b);i++)for(int j=i;j<=md;j++)h[j]+=h[j-i];
  bool bad=false; string out;
  for(int d=0;d<=md;d++){bas.push_back({});V cur;gen(0,0,d,cur);idx.push_back({});for(int i=0;i<(int)bas[d].size();i++)idx[d][bas[d][i]]=i;
    int q=corank(d,mu,(int)h[d]); if(q!=h[d]){bad=true;out+=" d="+to_string(d)+":"+to_string(q)+"(exp "+to_string(h[d])+",N="+to_string(bas[d].size())+")";}}
  printf("mu=%s/%s blocks",v[2],v[3]);for(int b:B)printf(" %d",b);printf(" deg<=%d %s%s\n",md,bad?"SINGULAR":"ok",out.c_str());}
