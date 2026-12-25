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
 int gbest=1e9; vector<int> gc; int K=rs; // number of temperatures, geometric T0..T1; swaps after every sweep
 struct R{vector<int>col;int f;}; vector<R> X(K); vector<double>TT(K); vector<int> st,mark(n,0);int stamp=0; uniform_real_distribution<double>U(0,1);
 for(int k=0;k<K;k++){TT[k]=T0*pow(T1/T0,k/(double)max(1,K-1));X[k].col.resize(n);for(int i=0;i<n;i++)X[k].col[i]=((rep[i][0]-rep[i][1])%3+3)%3;
  int f=0;for(auto&e:op)f+=X[k].col[e[0]]==X[k].col[e[1]];X[k].f=f;}
 vector<ll> acc(K,0); time_t t0=time(0); double lim=sweeps; ll it=0; double when=0;
 while(difftime(time(0),t0)<lim){ it++;
  for(int k=0;k<K;k++){auto&col=X[k].col;double T=TT[k];
   for(int s=0;s<n;s++){int i=rng()%n; int a=col[i],b=(a+1+rng()%3)%4; stamp++; st.clear();st.push_back(i);mark[i]=stamp;
    for(size_t q=0;q<st.size();q++){int u=st[q];for(int w:adj[u])if(mark[w]!=stamp&&(col[w]==a||col[w]==b)){mark[w]=stamp;st.push_back(w);}}
    int dE=0; for(int u:st){int cu=col[u],nu=cu==a?b:a; for(int w:opp[u]){ if(mark[w]==stamp)continue; dE+=(col[w]==nu)-(col[w]==cu);} }
    if(dE<=0||U(rng)<exp(-dE/T)){for(int u:st)col[u]=col[u]==a?b:a;X[k].f+=dE;if(X[k].f<gbest){gbest=X[k].f;gc=col;when=difftime(time(0),t0);}}
   }}
  for(int k=0;k+1<K;k++){double q=(X[k].f-X[k+1].f)*(1/TT[k]-1/TT[k+1]); if(q>=0||U(rng)<exp(q)){swap(X[k],X[k+1]);acc[k]++;}}
 }
 {int f=0;for(auto&e:op)f+=gc[e[0]]==gc[e[1]];assert(f==gbest);for(int i=0;i<n;i++)for(int j:adj[i])assert(gc[i]!=gc[j]);}
 fprintf(stderr,"%d+%da seed %s best %d f/|b| %.3f eta %.3f at %.0fs, %lld it; swaps",A,B,v[3],gbest,gbest/sqrt((double)N),(double)gbest*gbest/(2*N),when,it);
 for(int k=0;k+1<K;k++)fprintf(stderr," %.2f",acc[k]/(double)it); for(int k=0;k<K;k++)fprintf(stderr," [%.2f:%d]",TT[k],X[k].f); fprintf(stderr,"\n");
 printf("%d %d %d %.4f",A,B,gbest,(double)gbest*gbest/(2*N)); for(int i=0;i<n;i++)printf(" %d,%d:%d",rep[i][0],rep[i][1],gc[i]); puts("");
}
