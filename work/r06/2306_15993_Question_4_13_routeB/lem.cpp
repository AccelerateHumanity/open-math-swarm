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
  for(int x=0;x<n;x++){int px=0,d=0,cm=0;for(int y=0;y<n;y++)if(y!=x){px+=cst(x,y);d+=h[x][y];if(cst(x,y)&&less[y][x])cm++;}
   hAll[d-(n-1)]++; if(!px)continue;xs++;hA[d-(n-1)]++;
   // alpha: chains prefixes per set
   map<int,set<P>> pre;map<int,int> edge;for(auto p:D){int i=find(p.begin(),p.end(),x)-p.begin();int S=0;for(int j=0;j<i;j++)S|=1<<p[j];pre[S].insert(P(p.begin(),p.begin()+i));if(i+1<n){swap(p[i],p[i+1]);if(D.count(p))edge[S*16+p[i]]=S;}}
   int s=0;for(auto&e:edge)s+=pre[e.second].size()-1; if(cm)hA2[s-cm]++;
   int bad=0;for(auto&p:D){P q;for(int y:p)if(y!=x)q.push_back(y);for(int i=0;i+1<n-1;i++)if(cst(q[i],q[i+1]))bad++;}
   if(bad){failB++;if(ex++<2){printf("B fails x=%d size %zu:",x,D.size());if(D.size()<60)for(auto&p:D){printf(" ");for(int y:p)printf("%d",y);}puts("");}}
  }}
 printf("n=%d domains %ld const-x %ld failB %ld\n A(const x) d-(n-1):",n,cntD,xs,failB);int q=0;for(auto&z:hA)if(q++<6)printf(" %d:%ld",z.first,z.second);printf("\n A(all x):");q=0;for(auto&z:hAll)if(q++<6)printf(" %d:%ld",z.first,z.second);printf("\n A' sum(alpha-1)-|C-|:");q=0;for(auto&z:hA2)if(q++<6)printf(" %d:%ld",z.first,z.second);puts("");}
