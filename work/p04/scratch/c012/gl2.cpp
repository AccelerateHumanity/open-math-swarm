// Random search for counterexamples to Conjecture A.5 of arXiv 2608.30945 (local connectivity contraction).
// Variants: DEF=0 paper (paths may share terminal endpoints, pre-terminal convention), DEF=1 catalogue (one path per terminal, no convention)
// INT=0 internal vertices must be non-terminals; INT=1 internal vertices may be terminals outside T'.
#include <bits/stdc++.h>
using namespace std;
int DEF, INT;
mt19937_64 rng(12345);
struct Inst{ int N; vector<int> isT; vector<vector<char>> adj; vector<int> cap; }; // vertices 0..N-1
// maxflow on small graph
struct MF{ int n; vector<vector<int>> c; MF(int n):n(n),c(n,vector<int>(n,0)){}
 int run(int s,int t){int f=0; while(1){vector<int> par(n,-1);par[s]=s;queue<int>q;q.push(s);while(!q.empty()&&par[t]<0){int u=q.front();q.pop();for(int v=0;v<n;v++)if(par[v]<0&&c[u][v]>0){par[v]=u;q.push(v);}} if(par[t]<0)return f; int b=INT_MAX; for(int v=t;v!=s;v=par[v])b=min(b,c[par[v]][v]); for(int v=t;v!=s;v=par[v]){c[par[v]][v]-=b;c[v][par[v]]+=b;} f+=b; if(f>100)return f;}}};
const int BIG=1000;
bool locconn(const Inst&I,int v,const vector<int>&Tp){ // Tp: list of terminal vertex ids
  int N=I.N; vector<char> inTp(N,0); for(int t:Tp)inTp[t]=1;
  if(Tp.empty()) return true;
  if(DEF==0){ for(int t:Tp) if(I.adj[v][t]) return true; }
  // split graph: node x -> in=2x, out=2x+1; sink S=2N, for DEF1 terminals each to sink cap1
  MF mf(2*N+1); int S=2*N;
  for(int x=0;x<N;x++){
    bool allowed = !I.isT[x] || inTp[x] || (INT==1);
    if(!allowed) continue;
    if(inTp[x]){ mf.c[2*x][S]+= (DEF==0?BIG:1); continue; } // terminal in T': sink
    mf.c[2*x][2*x+1]= (x==v?BIG:1);
  }
  for(int x=0;x<N;x++) for(int y=0;y<N;y++) if(I.adj[x][y]&&x!=y){
    bool ax = (!I.isT[x]||INT==1) && !inTp[x]; bool ay = !I.isT[y]||inTp[y]||INT==1;
    if(ax&&ay) mf.c[2*x+1][2*y]+= (DEF==0 && x==v && inTp[y])?1:1;
  }
  int f=mf.run(2*v,S); return f>=(int)Tp.size();
}
bool cond(const Inst&I){
  vector<int> T; for(int x=0;x<I.N;x++) if(I.isT[x]) T.push_back(x);
  int k=T.size();
  for(int m=1;m<(1<<k);m++){ vector<int>Tp; int need=0; for(int i=0;i<k;i++) if(m>>i&1){Tp.push_back(T[i]); need+=I.cap[T[i]];}
    int cnt=0; for(int v=0;v<I.N;v++) if(!I.isT[v] && locconn(I,v,Tp)) cnt++;
    if(cnt<need) return false; }
  return true;
}
Inst removeV(const Inst&I,int r){ Inst J; J.N=I.N-1; for(int x=0;x<I.N;x++) if(x!=r){J.isT.push_back(I.isT[x]); J.cap.push_back(I.cap[x]);}
  J.adj.assign(J.N,vector<char>(J.N,0)); for(int x=0,a=0;x<I.N;x++){ if(x==r)continue; for(int y=0,b=0;y<I.N;y++){ if(y==r)continue; J.adj[a][b]=I.adj[x][y]; b++;} a++;} return J; }
Inst contract(const Inst&I,int p,int t){ Inst J=I; for(int x=0;x<I.N;x++){ if(I.adj[p][x]) J.adj[t][x]=1; if(I.adj[x][p]) J.adj[x][t]=1;} J.adj[t][t]=0; J.cap[t]--; return removeV(J,p);}
bool hasMove(const Inst&I){
  for(int t=0;t<I.N;t++) if(I.isT[t]&&I.cap[t]==0){ if(cond(removeV(I,t))) return true; }
  for(int p=0;p<I.N;p++) if(!I.isT[p]) for(int t=0;t<I.N;t++) if(I.isT[t]&&I.adj[p][t]&&I.cap[t]>=1){ if(cond(contract(I,p,t))) return true; }
  return false;
}

int countMoves(const Inst&I){ int c=0;
  for(int t=0;t<I.N;t++) if(I.isT[t]&&I.cap[t]==0){ if(cond(removeV(I,t))) c++; }
  for(int p=0;p<I.N;p++) if(!I.isT[p]) for(int t=0;t<I.N;t++) if(I.isT[t]&&I.adj[p][t]&&I.cap[t]>=1){ if(cond(contract(I,p,t))) c++; }
  return c;}
int main(int argc,char**argv){ DEF=atoi(argv[1]); INT=atoi(argv[2]); long restarts=atol(argv[3]); int maxm=atoi(argv[4]); int maxk=atoi(argv[5]); rng.seed(atol(argv[6])); int steps=atoi(argv[7]);
  int bestEver=1e9;
  for(long r=0;r<restarts;r++){
    int k=2+rng()%(maxk-1); int m=k+rng()%(maxm-k+1); int N=k+m; Inst I; I.N=N; I.isT.assign(N,0); for(int i=0;i<k;i++)I.isT[i]=1;
    I.adj.assign(N,vector<char>(N,0)); double pe=0.3+0.5*(rng()%1000)/1000.0;
    for(int x=0;x<N;x++)for(int y=0;y<N;y++) if(x!=y && !(I.isT[x]&&INT==0)) if((rng()%1000)<pe*1000) I.adj[x][y]=1;
    I.cap.assign(N,0); for(int i=0;i<k;i++) I.cap[i]=1; for(int j=0;j<m-k;j++) I.cap[rng()%k]++;
    if(!cond(I)) continue;
    int cur=countMoves(I);
    for(int s=0;s<steps && cur>0;s++){
      Inst J=I; int typ=rng()%10;
      if(typ<9){ int x=k+rng()%m, y=rng()%N; if(x==y) continue; J.adj[x][y]^=1; }
      else { int a=rng()%k,b=rng()%k; if(a==b||J.cap[a]<=1) continue; J.cap[a]--; J.cap[b]++; }
      if(!cond(J)) continue; int c=countMoves(J); if(c<=cur){ I=J; cur=c; }
    }
    if(cur<bestEver){bestEver=cur; fprintf(stderr,"restart %ld best %d (k=%d m=%d)\n",r,cur,k,m);}
    if(cur==0){ printf("COUNTEREXAMPLE k=%d m=%d caps:",k,m); for(int i=0;i<k;i++)printf(" %d",I.cap[i]); printf("\nedges:"); for(int x=0;x<N;x++)for(int y=0;y<N;y++) if(I.adj[x][y]) printf(" %d->%d",x,y); printf("\n"); fflush(stdout); }
  }
  printf("done restarts=%ld best=%d\n",restarts,bestEver);
}
