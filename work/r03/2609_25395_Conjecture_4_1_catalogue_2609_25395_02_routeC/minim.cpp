// minimise a counterexample: drop roots keeping A 2-closed and s_theta reachable (state cap -> treated as unreachable)
#include <bits/stdc++.h>
using namespace std; typedef array<signed char,8> V; typedef array<V,8> St; typedef array<int,8> Ro;
int C[8][8]; int th[8]={2,3,4,6,5,4,3,2}; int dt[8]={0,0,0,0,0,0,0,1}; size_t cap;
struct H{size_t operator()(const V&v)const{uint64_t x;memcpy(&x,&v,8);x*=0x9E3779B97F4A7C15ull;return x^(x>>29);}};
bool reach(const vector<Ro>&A,vector<Ro>&out){ vector<V> D;for(auto&a:A){V d;for(int i=0;i<8;i++){int q=0;for(int j=0;j<8;j++)q+=a[j]*C[j][i];d[i]=q;}D.push_back(d);}
 auto pr=[&](const V&w,int g){int t=0;for(int i=0;i<8;i++)t+=w[i]*A[g][i];return t;};
 auto sub=[&](V w,int g,int p){for(int i=0;i<8;i++)w[i]-=p*D[g][i];return w;};
 vector<unordered_set<V,H>> co(8); int no=6; int ord[]={7,0,6,1,5,2,4,3};
 for(int o=0;o<no;o++){int j=ord[o];V w{};w[j]=1;V t=w;for(int i=0;i<8;i++)t[i]-=th[j]*dt[i];vector<V> st{t};co[j].insert(t);while(!st.empty()){V x=st.back();st.pop_back();for(size_t g=0;g<A.size();g++){int p=pr(x,g);if(p<0){V y=sub(x,g,p);if(co[j].insert(y).second)st.push_back(y);}}}if(!co[j].count(w))return false;}
 St s0;for(int j=0;j<8;j++){s0[j]=V{};s0[j][j]=1;}unordered_set<V,H> seen;auto key=[&](const St&s){V k{};for(auto&x:s)for(int i=0;i<8;i++)k[i]+=x[i];return k;};
 V tk;for(int i=0;i<8;i++)tk[i]=1-29*dt[i]; vector<pair<St,vector<short>>> st;st.push_back({s0,{}});seen.insert(key(s0));
 // breadth first so the path is shortest
 for(size_t h=0;h<st.size()&&seen.size()<cap;h++){auto x=st[h].first;auto path=st[h].second;V k=key(x);
  for(size_t g=0;g<A.size();g++){if(pr(k,g)<=0)continue;bool good=true;St y;for(int o=0;o<8&&good;o++){int j=ord[o];int p=pr(x[j],g);y[j]=p?sub(x[j],g,p):x[j];if(p&&o<no&&!co[j].count(y[j]))good=false;}
   if(!good)continue;V ky=key(y);if(!seen.insert(ky).second)continue;auto q=path;q.push_back(g);if(ky==tk){out.clear();for(int z:q)out.push_back(A[z]);return true;}st.push_back({y,q});}}
 return false;}
int main(int c,char**v){int e[7][2]={{0,2},{2,3},{1,3},{3,4},{4,5},{5,6},{6,7}};for(int i=0;i<8;i++)C[i][i]=2;for(auto&p:e)C[p[0]][p[1]]=C[p[1]][p[0]]=-1;
 cap=atol(v[1]);mt19937 rng(atoi(v[2]));string line;vector<vector<Ro>> all;while(getline(cin,line)){stringstream ss(line);string s;vector<Ro>A;while(ss>>s){Ro a;for(int i=0;i<8;i++)a[i]=s[i]-'0';A.push_back(a);}all.push_back(A);}
 size_t best=999; while(true){auto A=all[rng()%all.size()];vector<Ro> p;if(!reach(A,p))continue;bool ch=true;
  while(ch){ch=false;shuffle(A.begin(),A.end(),rng);for(size_t i=0;i<A.size();i++){set<Ro> S(A.begin(),A.end());bool dec=false;for(auto&a:A){Ro d;for(int k=0;k<8;k++)d[k]=A[i][k]-a[k];if(S.count(d))dec=true;}if(dec)continue;auto B=A;B.erase(B.begin()+i);vector<Ro> q;if(reach(B,q)){A=B;p=q;ch=true;i--;}}}
  if(A.size()<=best){best=A.size();printf("|A|=%zu m=%zu A:",A.size(),p.size());for(auto&a:A){printf(" ");for(int x:a)printf("%d",x);}printf(" PATH:");for(auto&a:p){printf(" ");for(int x:a)printf("%d",x);}puts("");fflush(stdout);}
 }}
