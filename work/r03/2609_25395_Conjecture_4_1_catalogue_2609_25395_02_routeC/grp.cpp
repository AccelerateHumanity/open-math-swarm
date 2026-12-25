// given 2-closed A (theta not in A): is s_theta reachable from e by A-increasing paths in W(E8)?
// states: images of the 8 fundamental weights. pruning: every orbit projection must be co-reachable to its target.
#include <bits/stdc++.h>
using namespace std; typedef array<signed char,8> V; typedef array<V,8> St;
int C[8][8];
struct H{size_t operator()(const V&v)const{uint64_t x;memcpy(&x,&v,8);x*=0x9E3779B97F4A7C15ull;return x^(x>>29);}};
int main(int c,char**v){ int e[7][2]={{0,2},{2,3},{1,3},{3,4},{4,5},{5,6},{6,7}};for(int i=0;i<8;i++)C[i][i]=2;for(auto&p:e)C[p[0]][p[1]]=C[p[1]][p[0]]=-1;
 string line; int th[8]={2,3,4,6,5,4,3,2}; size_t cap=atol(v[1]); int ln=0;
 while(getline(cin,line)){ ln++; stringstream ss(line); string s; vector<array<int,8>> A; vector<V> D; while(ss>>s){array<int,8>a;V d;for(int i=0;i<8;i++)a[i]=s[i]-'0';for(int i=0;i<8;i++){int q=0;for(int j=0;j<8;j++)q+=a[j]*C[j][i];d[i]=q;}A.push_back(a);D.push_back(d);}
  auto pr=[&](const V&w,int g){int t=0;for(int i=0;i<8;i++)t+=w[i]*A[g][i];return t;};
  auto sub=[&](V w,int g,int p){for(int i=0;i<8;i++)w[i]-=p*D[g][i];return w;};
  int dt[8]={0,0,0,0,0,0,0,1};
  // co-reachable sets
  vector<unordered_set<V,H>> co(8); bool ok=true; int ord[]={7,0,6,1,5,2,4,3};
  printf("set %d |A|=%zu:",ln,A.size());
  for(int j:ord){ V w{};w[j]=1; V t=w;for(int i=0;i<8;i++)t[i]-=th[j]*dt[i]; vector<V> st{t};co[j].insert(t);while(!st.empty()){V x=st.back();st.pop_back();for(size_t g=0;g<A.size();g++){int p=pr(x,g);if(p<0){V y=sub(x,g,p);if(co[j].insert(y).second)st.push_back(y);}}}
   bool r=co[j].count(w);printf(" w%d:%d(%zu)",j+1,r,co[j].size());fflush(stdout);if(!r){ok=false;break;}}
  if(!ok){puts(" NO");continue;}
  // DFS in the group
  St s0;for(int j=0;j<8;j++){s0[j]=V{};s0[j][j]=1;} unordered_set<V,H> seen; auto key=[&](const St&s){V k{};for(auto&x:s)for(int i=0;i<8;i++)k[i]+=x[i];return k;};
  V tk;for(int i=0;i<8;i++){tk[i]=1-29*dt[i];} // rho - <rho,theta>theta, <rho,theta>=29
  vector<pair<St,vector<short>>> st;st.push_back({s0,{}});seen.insert(key(s0));bool found=false;
  while(!st.empty()&&!found&&seen.size()<cap){auto [x,path]=st.back();st.pop_back();
   for(size_t g=0;g<A.size()&&!found;g++){bool good=true;St y;V k=key(x);if(pr(k,g)<=0)continue;for(int j=0;j<8&&good;j++){int p=pr(x[j],g);y[j]=p?sub(x[j],g,p):x[j];if(p&&!co[j].count(y[j]))good=false;}
    if(!good)continue;V ky=key(y);if(!seen.insert(ky).second)continue;auto q=path;q.push_back(g);if(ky==tk){found=true;printf(" FOUND path length %zu:",q.size());for(int h:q){printf(" ");for(int i=0;i<8;i++)printf("%d",A[h][i]);}break;}st.push_back({y,q});}}
  printf(" visited %zu %s\n",seen.size(),found?"FOUND":(st.empty()?"EXHAUSTED-NO":"CAP"));fflush(stdout);}
}
