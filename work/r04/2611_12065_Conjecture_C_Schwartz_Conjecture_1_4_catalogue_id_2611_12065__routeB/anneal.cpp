// Minimise the fold count of good colorings of T(a+b*alpha) by annealing proper 4-colorings (Kempe-chain moves).
// usage: anneal a b seed sweeps T0 T1 [restarts]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<int,2> P;
int A,B; mt19937_64 rng;
ll N; // norm
// z=x+y al ; al^2=al-1
static P mul(P p,P q){return {p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0]+p[1]*q[1]};}
static P conjE(P p){return {p[0]+p[1],-p[1]};}
static int fdiv(ll a,ll b){ll q=a/b; if(a%b<0)q--; return q;}
// canonical representative of z modulo translations by beta(1+al)E and rotations by om=al^2 about 0
P L; // beta(1+al)
P redT(P z){ // lattice L*E, reduce: z - L*floor(z/L)
  ll n=(ll)3*N; P w=mul(z,conjE(L)); P q={fdiv(w[0],n),fdiv(w[1],n)}; P t=mul(L,q); return {z[0]-t[0],z[1]-t[1]};}
P canon(P z){P om={-1,1}; P best=redT(z); P c=z; for(int k=0;k<2;k++){c=mul(om,c); P r=redT(c); if(r<best)best=r;} return best;}
int main(int c,char**v){A=atoi(v[1]);B=atoi(v[2]);rng.seed(atoi(v[3]));ll sweeps=atoll(v[4]);double T0=atof(v[5]),T1=atof(v[6]);
 int rs=c>7?atoi(v[7]):1;
 N=(ll)A*A+A*B+B*B; L=mul({A,B},{1,1});
 map<P,int> id; vector<P> rep; 
 auto get=[&](P z){P r=canon(z);auto it=id.find(r);if(it!=id.end())return it->second;int k=rep.size();id[r]=k;rep.push_back(r);return k;};
 get({0,0}); P d[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
 vector<array<int,6>> nb; for(size_t i=0;i<rep.size();i++){array<int,6>a;for(int k=0;k<6;k++)a[k]=get({rep[i][0]+d[k][0],rep[i][1]+d[k][1]});nb.push_back(a);}
 int n=rep.size(); assert(n==N+2);
 vector<char> cone(n,0); cone[get({0,0})]=1;cone[get({A,B})]=1;cone[get(mul({A,B},{1,1}))]=1; {P q=mul({A,B},{0,1});cone[get(q)]=1;}
 {int s=0;for(char x:cone)s+=x;assert(s==3);}
 // edges as orbits: canonical (via midpoints 2z): key = canon of sorted endpoints pair ; use doubled midpoint in lattice scaled
 // opposite pairs: for edge z,z+dk, opposite z+d(k+1), z+d(k-1). enumerate each edge orbit once by midpoint 2z+dk modulo doubled group
 vector<array<int,2>> op; {set<P> seen; P L0=L; ll N0=N; 
  for(int i=0;i<n;i++)for(int k=0;k<6;k++){P m={2*rep[i][0]+d[k][0],2*rep[i][1]+d[k][1]}; L={2*L0[0],2*L0[1]};N=4*N0;P cm=canon(m);L=L0;N=N0; if(!seen.insert(cm).second)continue; op.push_back({nb[i][(k+1)%6],nb[i][(k+5)%6]});}
 } assert((ll)op.size()==3*N);
 vector<vector<int>> opp(n); for(auto&e:op){ if(e[0]!=e[1]){opp[e[0]].push_back(e[1]);opp[e[1]].push_back(e[0]);} }
 vector<vector<int>> adj(n); for(int i=0;i<n;i++){set<int>s(nb[i].begin(),nb[i].end());s.erase(i);adj[i]=vector<int>(s.begin(),s.end());}
 int gbest=1e9; vector<int> gc;
 for(int r=0;r<rs;r++){
  vector<int> col(n); // 3-colouring: (x-y) mod 3 not G-invariant? use invariance check
  for(int i=0;i<n;i++)col[i]=((rep[i][0]-rep[i][1])%3+3)%3;
  bool ok=true; for(int i=0;i<n;i++)for(int j:adj[i])if(col[i]==col[j])ok=false;
  assert(ok);
  auto energy=[&]{int f=0;for(auto&e:op)f+=col[e[0]]==col[e[1]];return f;};
  int f=energy(),best=f; vector<int> bc=col; vector<int> st,mark(n,0);int stamp=0;
  ll steps=sweeps*n; uniform_real_distribution<double>U(0,1);
  for(ll s=0;s<steps;s++){ double T=T0*pow(T1/T0,(double)s/steps);
   int i=rng()%n; int a=col[i],b=(a+1+rng()%3)%4; stamp++; st.clear();st.push_back(i);mark[i]=stamp;
   for(size_t q=0;q<st.size();q++){int u=st[q];for(int w:adj[u])if(mark[w]!=stamp&&(col[w]==a||col[w]==b)){mark[w]=stamp;st.push_back(w);}}
   int dE=0; for(int u:st){int cu=col[u],nu=cu==a?b:a; for(int w:opp[u]){ if(mark[w]==stamp)continue; dE+=(col[w]==nu)-(col[w]==cu);} }
   if(dE<=0||U(rng)<exp(-dE/T)){for(int u:st)col[u]=col[u]==a?b:a;f+=dE;if(f<best){best=f;bc=col;}}
  }
  col=bc; assert(energy()==best); if(best<gbest){gbest=best;gc=bc;}
  fprintf(stderr,"%d+%da seed %s run %d best %d eta %.3f\n",A,B,v[3],r,best,(double)best*best/(2*N));
 }
 printf("%d %d %d %.4f",A,B,gbest,(double)gbest*gbest/(2*N)); for(int i=0;i<n;i++)printf(" %d,%d:%d",rep[i][0],rep[i][1],gc[i]); puts("");
}
