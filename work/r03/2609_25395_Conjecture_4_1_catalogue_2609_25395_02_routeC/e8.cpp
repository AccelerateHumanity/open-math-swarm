// random maximal 2-closed A in Phi+(E8), theta not in A, theta in cone; tests reachability w_j -> w_j - c_j theta by A-descents
#include <bits/stdc++.h>
using namespace std; typedef array<int,8> V;
int C[8][8]; vector<V> R; map<V,int> id; int ip[240][240], sum_[240][240];
int dot(const V&a,const V&b){int s=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)s+=a[i]*C[i][j]*b[j];return s;}
V add(V a,const V&b,int k=1){for(int i=0;i<8;i++)a[i]+=k*b[i];return a;}
mt19937 rng;
struct Orb{ vector<vector<int>> desc; int start,target; size_t n;}; // v index -> per positive root image if descent else -1
int main(int c,char**v){ rng.seed(atoi(v[1])); int N=atoi(v[2]);
 for(int i=0;i<8;i++)C[i][i]=2; int e[7][2]={{0,2},{2,3},{1,3},{3,4},{4,5},{5,6},{6,7}}; for(auto&p:e)C[p[0]][p[1]]=C[p[1]][p[0]]=-1;
 for(int i=0;i<8;i++){V a{};a[i]=1;R.push_back(a);id[a]=i;}
 for(size_t k=0;k<R.size();k++)for(int i=0;i<8;i++){V a=R[k];int p=0;for(int j=0;j<8;j++)p+=a[j]*C[j][i];a[i]-=p;if(!id.count(a)){id[a]=R.size();R.push_back(a);}}
 assert(R.size()==240); V th={2,3,4,6,5,4,3,2}; int T=id[th];
 auto neg=[&](int a){V z{};return id[add(z,R[a],-1)];};
 vector<int> ng(240); for(int i=0;i<240;i++)ng[i]=neg(i);
 for(int i=0;i<240;i++)for(int j=0;j<240;j++){ip[i][j]=dot(R[i],R[j]);sum_[i][j]=ip[i][j]==-1?id[add(R[i],R[j])]:-1;}
 vector<int> pos; for(int i=0;i<240;i++){bool p=true;for(int x:R[i])if(x<0)p=false;if(p)pos.push_back(i);}
 vector<int> L1,L0; for(int i:pos){if(ip[i][T]==1)L1.push_back(i); if(ip[i][T]==0)L0.push_back(i);} // L0 = positive E7
 // orbits, vectors as pairings with simple roots
 vector<Orb> O; int ord[]={7,0,6,1,5}; int cj[]={2,2,3,3,4}; int no=atoi(v[3]);
 auto pr=[&](const V&w,int a){int s=0;for(int i=0;i<8;i++)s+=w[i]*R[a][i];return s;};
 auto refl=[&](V w,int a,int p){for(int i=0;i<8;i++){int q=0;for(int j=0;j<8;j++)q+=R[a][j]*C[j][i];w[i]-=p*q;}return w;};
 for(int o=0;o<no;o++){ map<V,int> m; vector<V> l; V w{};w[ord[o]]=1;m[w]=0;l.push_back(w);
  for(size_t k=0;k<l.size();k++)for(int i=0;i<8;i++){V x=refl(l[k],i,l[k][i]);if(!m.count(x)){m[x]=l.size();l.push_back(x);}}
  Orb q;q.n=l.size();q.start=0;q.desc.assign(l.size(),vector<int>(240,-1));
  for(size_t k=0;k<l.size();k++)for(int a:pos){int p=pr(l[k],a);if(p>0)q.desc[k][a]=m[refl(l[k],a,p)];}
  q.target=q.desc[0][T];assert(pr(l[0],T)==cj[o]);O.push_back(q);fprintf(stderr,"orbit %d size %zu\n",ord[o]+1,l.size());}
 // A as subset of roots with level>=0 ; closed & antisymmetric; no theta
 map<vector<int>,long> hist; 
 for(int it=0;it<N;it++){
  vector<char> in(240,0);
  auto tryadd=[&](int a,vector<char> S)->pair<bool,vector<char>>{ vector<int> q{a}; if(S[ng[a]])return {false,S}; if(!S[a])S[a]=1;
    for(size_t k=0;k<q.size();k++){int x=q[k]; for(int y=0;y<240;y++)if(S[y]&&sum_[x][y]>=0){int z=sum_[x][y]; if(S[z])continue; if(z==T||S[ng[z]])return {false,S}; S[z]=1;q.push_back(z);} }
    return {true,S};};
  // seed four orthogonal level-1 roots summing to 2 theta
  int a=L1[rng()%56]; vector<int> b; for(int x:L1)if(ip[a][x]==0)b.push_back(x); int bb=b[rng()%b.size()]; vector<int> d;
  for(int x:b)if(ip[x][bb]==0){V z=add(add(add(add(V{},th,2),R[a],-1),R[bb],-1),R[x],-1);if(id.count(z)&&ip[id[z]][T]==1)d.push_back(x);}
  if(d.empty()){it--;continue;} int x=d[rng()%d.size()]; int y=id[add(add(add(add(V{},th,2),R[a],-1),R[bb],-1),R[x],-1)];
  for(int z:{a,bb,x,y})in[z]=1;
  // random order additions, candidates: level1, and +-L0, bias random
  vector<int> cand=L1; double bias=(rng()%3)/2.0; vector<pair<double,int>> cc; for(int z:L1)cc.push_back({(rng()%1000)/1000.0+bias,z}); for(int z:L0){cc.push_back({(rng()%1000)/1000.0+.5,z});cc.push_back({(rng()%1000)/1000.0+.5,ng[z]});}
  sort(cc.begin(),cc.end()); for(auto&p:cc)if(!in[p.second]){auto r=tryadd(p.second,in);if(r.first)in=r.second;}
  // choose random positive system of E7 containing A0: find w in W(E7) with w A0 >0: use rho-like functional sum + random: greedy reflect by simple roots s of E7 with -s in A0 or randomly s not in +-A0
  int sz0=0,sz1=0; for(int z=0;z<240;z++)if(in[z]){if(ip[z][T]==0)sz0++;else sz1++;}
  auto app=[&](int s){vector<char> n(240,0);for(int z=0;z<240;z++)if(in[z]){n[id[add(R[z],R[s],-ip[z][s])]]=1;}in=n;};
  long guard=0;
  while(true){ vector<int> ns; for(int s=0;s<7;s++)if(in[ng[s]])ns.push_back(s); 
    if(ns.empty()){ bool ok=true; for(int z:L0)if(in[ng[z]])ok=false; if(ok)break; fprintf(stderr,"?");break;}
    app(ns[rng()%ns.size()]); if(++guard>100000){fprintf(stderr,"guard\n");break;} }
  int walks=20; for(int w=0;w<walks;w++){
   vector<int> A; for(int z:pos)if(in[z])A.push_back(z);
   vector<int> res; for(auto&q:O){ vector<char> s(q.n,0); vector<int> st{q.start}; s[q.start]=1; while(!st.empty()){int k=st.back();st.pop_back();for(int g:A){int m=q.desc[k][g];if(m>=0&&!s[m]){s[m]=1;st.push_back(m);}}} int r=s[q.target];res.push_back(r); if(!r)break;}
   res.push_back(1000+sz0*100+sz1); hist[res]++;
   if((int)res.size()==no+1&&res[no-1]==1){printf("ALL REACHED A=");for(int g:A){for(int i=0;i<8;i++)printf("%d",R[g][i]);printf(" ");}puts("");fflush(stdout);}
   for(int k=0;k<8;k++){vector<int> f;for(int s=0;s<7;s++)if(!in[s])f.push_back(s);if(f.empty())break;app(f[rng()%f.size()]);}
  }}
 map<vector<int>,pair<long,set<int>>> H; for(auto&p:hist){auto k=p.first;int s=k.back();k.pop_back();H[k].first+=p.second;H[k].second.insert(s-1000);}
 for(auto&p:H){for(int x:p.first)printf("%d ",x);printf(": %ld  sizes(A0*100+A1):",p.second.first);int n=0;for(int s:p.second.second)if(n++<25)printf(" %d",s);puts("");}
}
