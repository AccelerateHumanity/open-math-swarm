// Cographic case of Conjecture 2 (Question 1 of arXiv:2302.01445).
// G = union of two edge-disjoint spanning trees A,B on n vertices (multigraph allowed).
// Seek ordering a1 b1 a2 b2 ... a_r b_r (r=n-1) such that every bond of G contains
// two consecutive elements.  Exhaustive over tree pairs: A over unlabeled-tree reps,
// B over all labeled trees (Pruefer).  Mode 'rand' samples random pairs for larger n.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int U;
int n,r; vector<pair<int,int>> E; // edges 0..r-1 in A, r..2r-1 in B
vector<U> bonds; int pos[64]; int seqv[64]; U used;
long long nodes;
vector<pair<int,int>> pruefer(const vector<int>&c,int n){ vector<int>deg(n,1);for(int x:c)deg[x]++;
 vector<pair<int,int>>ed; for(int x:c){for(int j=0;j<n;j++)if(deg[j]==1){ed.push_back({j,x});deg[j]--;deg[x]--;break;}}
 int u=-1,v=-1;for(int j=0;j<n;j++)if(deg[j]==1){if(u<0)u=j;else v=j;} ed.push_back({u,v});return ed;}
bool connected(U X){ // X vertex mask, induced subgraph on X connected
 if(!X)return false; U seen=X&(-X),fr=seen; while(fr){U nf=0; for(auto&e:E){ if((fr>>e.first&1)&&(X>>e.second&1)&&!(seen>>e.second&1))nf|=1u<<e.second; if((fr>>e.second&1)&&(X>>e.first&1)&&!(seen>>e.first&1))nf|=1u<<e.first;} seen|=nf;fr=nf;} return seen==X;}
void computeBonds(){ bonds.clear(); U full=(1u<<n)-1; for(U X=1;X<full;X++){ if(!(X&1))continue; if(connected(X)&&connected(full^X)){U m=0; for(int i=0;i<2*r;i++){auto&e=E[i]; if(((X>>e.first)&1)!=((X>>e.second)&1))m|=1u<<i;} bonds.push_back(m);} } }
// DFS
vector<char> sat;
bool dfs(int k){ // positions 0..k-1 filled
 nodes++;
 if(k==2*r) return true;
 int side=k&1; // 0 -> A
 for(int i=side*r;i<side*r+r;i++){ if(used>>i&1)continue;
  used|=1u<<i; seqv[k]=i;
  // new pair (seqv[k-1], i)
  vector<int> newly; bool ok=true;
  if(k>0){U p=(1u<<seqv[k-1])|(1u<<i); for(size_t b=0;b<bonds.size();b++) if(!sat[b]&&(bonds[b]&p)==p){sat[b]=1;newly.push_back(b);} }
  for(size_t b=0;b<bonds.size()&&ok;b++) if(!sat[b]){ U rem=bonds[b]&~used; if(!rem){ok=false;break;}
     // if exactly one unplaced element and last placed not in bond: the unplaced one can only pair with future elements, all of which outside bond except none -> fail
     U Am=(1u<<r)-1, Bm=Am<<r; U nextSide = (side==0)?Bm:Am; // side of position k+1
     bool poss = ((rem&Am)&&(rem&Bm)) || ((bonds[b]>>i&1) && (rem&nextSide));
     if(!poss) ok=false; }
  if(ok&&dfs(k+1)) {used&=~(1u<<i); for(int b:newly)sat[b]=0; return true;}
  used&=~(1u<<i); for(int b:newly)sat[b]=0;
 }
 return false;}
bool useCached=false; vector<U> bondsG; int permv[64];
bool check(){ if(useCached){ bonds.clear(); for(U m:bondsG){U t=0; for(int j=0;j<2*r;j++) if(m>>j&1) t|=1u<<permv[j]; bonds.push_back(t);} } else computeBonds(); sat.assign(bonds.size(),0); used=0; return dfs(0);}
string canon(int v,int p,vector<vector<int>>&adj){vector<string>c;for(int w:adj[v])if(w!=p)c.push_back(canon(w,v,adj));sort(c.begin(),c.end());string s="(";for(auto&x:c)s+=x;return s+")";}
string treeCanon(vector<pair<int,int>>&ed,int n){vector<vector<int>>adj(n);for(auto&e:ed){adj[e.first].push_back(e.second);adj[e.second].push_back(e.first);}
 string best="~";for(int v=0;v<n;v++){string s=canon(v,-1,adj);if(s<best)best=s;}return best;}
void report(){ printf("COUNTEREXAMPLE n=%d edges:",n); for(int i=0;i<2*r;i++)printf(" %c%d-%d",i<r?'A':'B',E[i].first,E[i].second); puts(""); fflush(stdout);}

// ---- g6 mode: simple graphs from stdin, all decompositions into two spanning trees (edge 0 in A)
vector<pair<int,int>> GE; long long ndec=0,nbad=0,ngr=0;
int fa[2][32];
int fnd(int s,int x){while(fa[s][x]!=x)x=fa[s][x];return x;}
vector<int> side_;
void rec(int i,int ca,int cb){
 int m=GE.size(); if(i==m){ E.clear(); for(int j=0;j<m;j++)if(side_[j]==0){permv[j]=E.size();E.push_back(GE[j]);} for(int j=0;j<m;j++)if(side_[j]==1){permv[j]=E.size();E.push_back(GE[j]);}
   ndec++; if(getenv("COUNTONLY")) return; if(!check()){nbad++;report();} else if(getenv("PRINT")&&ndec%997==1){ printf("SOL %d",n); for(int j=0;j<2*r;j++)printf(" %d-%d",E[seqv[j]].first,E[seqv[j]].second); puts("");} return;}
 for(int s=0;s<2;s++){ if(i==0&&s==1)continue; if(s==0&&ca==n-1)continue; if(s==1&&cb==n-1)continue;
   int u=fnd(s,GE[i].first),v=fnd(s,GE[i].second); if(u==v)continue;
   fa[s][u]=v; side_[i]=s; rec(i+1,ca+(s==0),cb+(s==1)); fa[s][u]=u; }
}
int mainG6(){ char buf[256]; long long lo=0,hi=1LL<<60,idx=0; if(getenv("LO"))lo=atoll(getenv("LO")); if(getenv("HI"))hi=atoll(getenv("HI")); while(scanf("%255s",buf)==1){ idx++; if(idx<=lo||idx>hi) continue; string s=buf; int nn=s[0]-63; n=nn;r=n-1; GE.clear(); int k=0;
  for(int j=1;j<nn;j++)for(int i=0;i<j;i++){ int byte=s[1+k/6]-63; int bit=(byte>>(5-k%6))&1; if(bit)GE.push_back({i,j}); k++;}
  for(int s2=0;s2<2;s2++)for(int x=0;x<n;x++)fa[s2][x]=x; side_.assign(GE.size(),0); ngr++; E=GE; computeBonds(); bondsG=bonds; useCached=true; long long d0=ndec; rec(0,0,0);
  if(ndec==d0) fprintf(stderr,"graph %s has no decomposition\n",buf);
 } printf("graphs %lld decompositions %lld bad %lld nodes %lld\n",ngr,ndec,nbad,nodes); return 0;}
int main(int argc,char**argv){ string mode=argv[1]; if(mode=="g6") return mainG6(); n=atoi(argv[2]); r=n-1;
 if(mode=="exh"){ int L=n-2; long long tot=1; for(int i=0;i<L;i++)tot*=n;
  set<string> seen; vector<vector<pair<int,int>>> reps;
  for(long long c=0;c<tot;c++){vector<int>code(L);long long t=c;for(int i=0;i<L;i++){code[i]=t%n;t/=n;} auto ed=pruefer(code,n); string s=treeCanon(ed,n); if(!seen.count(s)){seen.insert(s);reps.push_back(ed);} }
  if(n==2){reps={{{0,1}}};tot=1;}
  printf("n=%d unlabeled trees %zu\n",n,reps.size());
  long long cnt=0,bad=0;
  for(auto&A:reps) for(long long c=0;c<tot;c++){vector<int>code(L);long long t=c;for(int i=0;i<L;i++){code[i]=t%n;t/=n;} auto B=(n==2)?vector<pair<int,int>>{{0,1}}:pruefer(code,n);
    E=A; for(auto&e:B)E.push_back(e); cnt++; if(!check()){bad++;report();} }
  printf("n=%d graphs %lld bad %lld nodes %lld\n",n,cnt,bad,nodes);
 } else { int N=atoi(argv[3]); mt19937 g(atoi(argv[4])); long long bad=0; long long maxn=0;
  for(int it=0;it<N;it++){ vector<int>c1(n-2),c2(n-2); for(auto&x:c1)x=g()%n; for(auto&x:c2)x=g()%n; E=pruefer(c1,n); auto B=pruefer(c2,n); for(auto&e:B)E.push_back(e);
   long long n0=nodes; if(!check()){bad++;report();} maxn=max(maxn,nodes-n0);} printf("rand n=%d samples %d bad %lld maxnodes %lld\n",n,N,bad,maxn);}
}
