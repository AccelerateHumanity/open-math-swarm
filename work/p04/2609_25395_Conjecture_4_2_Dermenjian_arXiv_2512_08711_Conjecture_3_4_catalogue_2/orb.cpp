// orbit graphs for e8cegar.py: nodes x^{-1}lambda between lambda and s_theta lambda, edges labelled by roots != theta
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<int,8> V;
static int C[8][8],N; static vector<V> R,Rw; struct G{vector<vector<pair<int,int>>> out; int e;}; static vector<G> Gs;
static int ip(const V&a,const V&b){int s=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)s+=a[i]*C[i][j]*b[j];return s;}
static int ht(const V&a){int s=0;for(int x:a)s+=x;return s;}
static u key(const V&v){u k=0;for(int x:v)k=k<<8|(u)(x&255);return k;}
extern "C" int init(int*roots){ for(int i=0;i<8;i++)C[i][i]=2; int E[7][2]={{0,2},{2,3},{3,4},{4,5},{5,6},{6,7},{1,3}}; for(auto&e:E)C[e[0]][e[1]]=C[e[1]][e[0]]=-1;
 set<V> S; vector<V> st; for(int i=0;i<8;i++){V e{};e[i]=1;S.insert(e);st.push_back(e);} while(st.size()){V r=st.back();st.pop_back();for(int i=0;i<8;i++){V e{};e[i]=1;int d=ip(r,e);if(d<0){V q=r;q[i]-=d;if(S.insert(q).second)st.push_back(q);}}}
 R.assign(S.begin(),S.end()); sort(R.begin(),R.end(),[](const V&a,const V&b){return make_pair(ht(a),a)<make_pair(ht(b),b);}); N=R.size(); Rw.resize(N); for(int k=0;k<N;k++)for(int i=0;i<8;i++){Rw[k][i]=0;for(int j=0;j<8;j++)Rw[k][i]+=C[i][j]*R[k][j]; roots[8*k+i]=R[k][i];} return N;}
extern "C" int build(int*lam,int*nodes,long long*edges){ V l;for(int i=0;i<8;i++)l[i]=lam[i]; V T=R[N-1],lim; int m=0;for(int i=0;i<8;i++)m+=l[i]*T[i]; for(int i=0;i<8;i++)lim[i]=m*T[i];
 // node: nu = lambda - v in root coordinates; go down from the end (nu=lim) towards nu=0
 vector<V> q{lim}; unordered_map<u,int> id; id[key(lim)]=0; vector<vector<pair<int,int>>> in(1); 
 for(size_t h=0;h<q.size();h++){ for(int k=0;k<N-1;k++){ int g=0; V x=q[h]; for(int i=0;i<8;i++)g+=l[i]*R[k][i]-Rw[k][i]*x[i]; if(g>=0)continue; bool ok=true; for(int i=0;i<8;i++){x[i]+=g*R[k][i];ok&=x[i]>=0;} if(!ok){puts("negative?");return -1;} auto it=id.emplace(key(x),(int)q.size()); if(it.second){q.push_back(x);in.push_back({});} in[h].push_back({k,it.first->second}); } }
 // reverse roles: search starts at nu=lim (index 0) and must arrive at nu=0
 G g; g.out=in; auto it=id.find(0); if(it==id.end())return -2; g.e=it->second; *nodes=q.size(); *edges=0; for(auto&o:g.out)*edges+=o.size(); Gs.push_back(g); return Gs.size()-1; }
static bool run(const G&g,const char*A,vector<char>&seen,vector<int>&q,vector<int>&log){ while(q.size()){int i=q.back();q.pop_back();for(auto&p:g.out[i])if(A[p.first]&&!seen[p.second]){seen[p.second]=1;log.push_back(p.second);if(p.second==g.e)return true;q.push_back(p.second);}}return false;}
extern "C" int reach(int gi,const char*A){const G&g=Gs[gi];vector<char>seen(g.out.size());seen[0]=1;vector<int>q{0},log;return run(g,A,seen,q,log);}
extern "C" int maximal(int gi,char*A,const int*order,int no){const G&g=Gs[gi];vector<char>seen(g.out.size());seen[0]=1;vector<int>q{0},log;if(run(g,A,seen,q,log))return 1; for(int o=0;o<no;o++){int a=order[o];if(A[a])continue;A[a]=1;log.clear();q.clear();for(size_t i=0;i<seen.size();i++)if(seen[i])for(auto&p:g.out[i])if(p.first==a&&!seen[p.second]){seen[p.second]=1;log.push_back(p.second);q.push_back(p.second);} if(seen[g.e]||run(g,A,seen,q,log)){A[a]=0;for(int j:log)seen[j]=0;}}return 0;}
