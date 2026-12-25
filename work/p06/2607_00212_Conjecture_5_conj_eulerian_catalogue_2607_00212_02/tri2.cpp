// AND-OR search from a triangle segment a b c a: min degree >=4. State = cyclic word of known visits; arcs: open residue 0,1,2 or 3 = exactly one edge.
// Expand an open arc of our choice at one end; all cases must close (solvable). args: m mod 3, max reversals, maxdepth
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,2>> W; // (vertex, arc residue to next in {0,1,2})
int R,MAXD;

int ZMAX=2,BLK=1,TR=1;
// generic colouring test. arcs: 0->3 edges, 1->4 edges, 2->5 edges, 3-> exactly 1 edge.
bool good(const W&T){ int n=T.size(); int m=0; int tm[64]; int cl[400],vx[400];
  for(int i=0;i<n;i++){tm[i]=m; m+=T[i][1]==3?1:T[i][1]+3;}
  for(int t=0;t<m;t++)vx[t]=-1; for(int i=0;i<n;i++)vx[tm[i]]=T[i][0];
  // step at time t between edge t (ends at time t) and edge t+1. edge e in 0..m-1 : from time e-1 to e.
  int st[400];
  auto test=[&]()->bool{ int s=0;for(int t=0;t<m;t++)s+=st[t]; if(((s%3)+3)%3)return false;
    cl[0]=0; for(int e=1;e<m;e++)cl[e]=((cl[e-1]+st[e-1])%3+3)%3;
    for(int e=0;e<m;e++){int a=vx[(e-1+m)%m],b=vx[e]; int pc[3]={0,0,0}; pc[cl[(e-1+m)%m]]++;pc[cl[(e+1)%m]]++;
      bool cand=pc[0]==2||pc[1]==2||pc[2]==2||a>=0||b>=0; if(!cand)continue;
      for(int x=0;x<n;x++){int t=tm[x];if(t==e||t==(e-1+m)%m)continue; if(T[x][0]==a||T[x][0]==b){for(int i=0;i<3;i++)pc[i]+=(cl[t]==i)+(cl[(t+1)%m]==i)-1;}}
      for(int i=0;i<3;i++)if(pc[i]>1)return false;}
    return true;};
  for(int t=0;t<m;t++)st[t]=1;
  if(test())return true;
  auto withz=[&]()->bool{ if(test())return true; if(ZMAX==0)return false; for(int i=0;i<n;i++){int o=st[tm[i]];st[tm[i]]=0;bool r=test();
      if(!r&&ZMAX>1)for(int j=i+1;j<n&&!r;j++){int o2=st[tm[j]];st[tm[j]]=0;r=test();st[tm[j]]=o2;}
      st[tm[i]]=o;if(r)return true;}return false;};
  if(withz())return true;
  if(!BLK)return false;
  // reversed block of steps from time p to q-1 ; boundaries near known visits
  vector<int> B;for(int i=0;i<n;i++){B.push_back(tm[i]);B.push_back((tm[i]+1)%m);} sort(B.begin(),B.end());B.erase(unique(B.begin(),B.end()),B.end());
  for(int p:B)for(int q:B)if(p<q){for(int t=0;t<m;t++)st[t]=(t>=p&&t<q)?-1:1; if(withz())return true;}
  return false;}
W canon(const W&T){int n=T.size();W best;for(int d=0;d<2;d++){W U(n);if(!d)U=T;else for(int i=0;i<n;i++)U[i]={T[n-1-i][0],T[((n-2-i)%n+n)%n][1]};
  for(int r=0;r<n;r++){W X(U.begin()+r,U.end());X.insert(X.end(),U.begin(),U.begin()+r);if(best.empty()||X<best)best=X;}}return best;}
int solv(const W&T0){ set<W> seen; vector<W> cur{canon(T0)}; seen.insert(cur[0]); 
  for(int d=0;;d++){ for(auto&x:cur)if(good(x))return d; if(d==MAXD||cur.empty())return -1;
    vector<W> nx; for(auto&T:cur){int n=T.size();for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(T[i][0]==T[j][0]){
      W U=T; for(int t=i+1;t<j;t++)U[t][0]=T[i+j-t][0]; for(int t=i;t<j;t++)U[t][1]=T[i+j-1-t][1];
      U=canon(U); if(seen.insert(U).second)nx.push_back(U);}} cur=nx;}}

string show(const W&T){string s;for(auto&x:T){s+=char('a'+x[0]);s+="012-"[x[1]];}return s;}
W relabel(W T){map<int,int>M;for(auto&x:T){if(!M.count(x[0])){int s=M.size();M[x[0]]=s;}x[0]=M[x[0]];}return T;}
W fcanon(const W&T){int n=T.size();W best;for(int d=0;d<2;d++){W U(n);if(!d)U=T;else for(int i=0;i<n;i++)U[i]={T[n-1-i][0],T[((n-2-i)%n+n)%n][1]};
  for(int r=0;r<n;r++){W X(U.begin()+r,U.end());X.insert(X.end(),U.begin(),U.begin()+r);X=relabel(X);if(best.empty()||X<best)best=X;}}return best;}
int solvf(const W&T){W U=T;return solv(U);}
bool valid(const W&T){int n=T.size();set<pair<int,int>>E;for(int i=0;i<n;i++)if(T[i][1]==3){int a=T[i][0],b=T[(i+1)%n][0];if(a==b)return false;if(!E.insert({min(a,b),max(a,b)}).second)return false;}return true;}
map<W,int> solM; int S(const W&c){auto it=solM.find(c);if(it!=solM.end())return it->second;return solM[c]=solvf(c);}
// children of expanding open arc g (new time right after visit g)
vector<W> kids(const W&T,int g){vector<W> out;set<W> s;int n=T.size();int L=T[g][1];int nv=0;for(auto&x:T)nv=max(nv,x[0]+1);
  auto add=[&](const W&X){if(!valid(X))return;W c=fcanon(X);if(!s.insert(c).second)return;if(S(c)<0)out.push_back(c);};
  if(L==1){W X=T;X[g][1]=3;add(X);}
  for(int y=0;y<=nv;y++){W U=T;U[g][1]=3;U.insert(U.begin()+g+1,{y,(L+2)%3});if(!valid(U))continue;
    if(y<nv){add(U);continue;}
    int N=U.size();for(int h=0;h<N;h++)if(U[h][1]!=3)for(int a=0;a<3;a++){W X=U;int l=X[h][1];X[h][1]=a;X.insert(X.begin()+h+1,{y,(l-a+3)%3});add(X);}}
  return out;}
map<W,int> closed; // depth at which proven
map<W,int> failed; // depth budget failed
long nodes=0; vector<W> leafs;
bool close_(const W&T,int d){ auto it=closed.find(T);if(it!=closed.end())return true; if(d==0)return false; auto f=failed.find(T);if(f!=failed.end()&&f->second>=d)return false; nodes++;
  int n=T.size(); vector<pair<int,vector<W>>> opt; W Rv(n);
  for(int dir=0;dir<2;dir++){W U=T;if(dir)for(int i=0;i<n;i++)U[i]={T[n-1-i][0],T[((n-2-i)%n+n)%n][1]};
    for(int g=0;g<n;g++)if(U[g][1]!=3){auto k=kids(U,g);if(k.empty()){closed[T]=1;return true;}opt.push_back({(int)k.size(),k});}}
  if(opt.empty()){printf("FULLY CLOSED UNSOLVABLE %s\n",show(T).c_str());fflush(stdout);return false;}
  sort(opt.begin(),opt.end()); int tried=0; for(auto&o:opt){ if(++tried>4)break; bool ok=true;for(auto&k:o.second)if(!close_(k,d-1)){ok=false;break;} if(ok){closed[T]=d;return true;}}
  failed[T]=d;return false;}
int main(int c,char**v){R=atoi(v[1]);MAXD=atoi(v[2]);int K=atoi(v[3]);if(c>4){ZMAX=atoi(v[4]);BLK=atoi(v[5]);}
  for(int d=1;d<=K;d++){bool all=true;nodes=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int e=0;e<2;e++){W T{{0,3},{1,3},{2,3},{0,a},{1+e,b},{2-e,(6+R-a-b)%3}};T=fcanon(T);if(S(T)>=0)continue;bool r=close_(T,d);printf("depth %d start %s closed %d nodes %ld closedstates %zu tested %zu\n",d,show(T).c_str(),r,nodes,closed.size(),solM.size());fflush(stdout);all&=r;}if(all){puts("ALL CLOSED");break;}}
}
