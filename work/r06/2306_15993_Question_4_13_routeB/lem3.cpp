// tests lemmas on random non-ample full connected domains. A: d(x)-(n-1); A': sum(alpha-1)-|C-|; B: const x => D-x full
#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; int n;
int main(int c,char**v){n=atoi(v[1]);double T=atof(v[2]);mt19937 g(atoi(v[3]));auto t0=chrono::steady_clock::now();
 long cntD=0,failB=0,xs=0;map<int,long> hA,hA2,hAll;int ex=0;map<int,long> hB;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){
  vector<array<int,3>> cnt(n*n*n);
  auto ins=[&](const P&p,bool commit){ int r[16];for(int i=0;i<n;i++)r[p[i]]=i;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){auto&A=cnt[(a*n+b)*n+d];
     int pa=(r[b]<r[a])+(r[d]<r[a]),pb=(r[a]<r[b])+(r[d]<r[b]),pd=3-pa-pb;int x=A[0]|1<<pa,y=A[1]|1<<pb,z=A[2]|1<<pd;if(!commit){if(x==7&&y==7&&z==7)return false;}else A={x,y,z};}return true;};
  P id(n);iota(id.begin(),id.end(),0);set<P>D{id};vector<P>F;ins(id,true);
  auto push=[&](P p){for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(!D.count(p))F.push_back(p);swap(p[i],p[i+1]);}};push(id);int mode=g()%4?1+g()%(3*n):0;
  while(!F.empty()){int L=F.size();int i=mode?L-1-g()%min(L,mode):g()%L;P p=F[i];F.erase(F.begin()+i);if(D.count(p)||!ins(p,false))continue;ins(p,true);D.insert(p);push(p);}
  vector<vector<int>> h(n,vector<int>(n)),less(n,vector<int>(n));
  for(auto p:D){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)less[p[i]][p[j]]=1;for(int i=0;i+1<n;i++){swap(p[i],p[i+1]);if(D.count(p))h[p[i]][p[i+1]]++;swap(p[i],p[i+1]);}}
  // h symmetric now counts each edge once per unordered pair
  auto cst=[&](int a,int b){return !(less[a][b]&&less[b][a]);};
  int k=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)k+=cst(a,b);if(!k)continue;cntD++;
  vector<int> rem(n,1),con(n),mn(n,1),mxx(n,1);vector<vector<int>> bt(n,vector<int>(n));
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&cst(a,b)){con[a]=1;if(less[a][b]){mn[b]=0;mxx[a]=0;}}
  for(auto&p:D)for(int i=0;i+2<n;i++)if(cst(p[i],p[i+2])){rem[p[i+1]]=0;bt[p[i+1]][p[i]]=bt[p[i+1]][p[i+2]]=1;}
  int any=0,anyc=0,anycmin=0,allm=1;for(int x=0;x<n;x++){any|=rem[x];anyc|=rem[x]&&con[x];if(con[x]&&(mn[x]))anycmin|=rem[x];if(con[x]&&mn[x]&&!rem[x])allm=0;}
  // first/last elements
  auto w=bt;for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)w[i][j]|=w[i][k]&&w[k][j];int cyc=0;for(int i=0;i<n;i++)cyc|=w[i][i];
  hB[0]+=!any;hB[1]+=!anyc;hB[2]+=!anycmin;hB[3]+=!allm;hB[4]+=cyc;int nr=0;for(int x=0;x<n;x++)if(con[x]&&!rem[x])nr++;hB[10+nr]++;
}
 printf("n=%d domains %ld const-x %ld failB %ld\n A(const x) d-(n-1):",n,cntD,xs,failB);int q=0;for(auto&z:hA)if(q++<6)printf(" %d:%ld",z.first,z.second);printf("\n A(all x):");q=0;for(auto&z:hAll)if(q++<6)printf(" %d:%ld",z.first,z.second);printf("\n A' sum(alpha-1)-|C-|:");q=0;for(auto&z:hA2)if(q++<6)printf(" %d:%ld",z.first,z.second);puts(""); for(auto&z:hB)printf(" [%d]=%ld",z.first,z.second);puts("");}