// Behaviours of 3-legged gadgets under edge 3-colourings (walk relaxation), iterated substitution.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
// behaviour: colours c[3], T[x]=mask of exits reachable entering at x (x excluded), R=bitmask over (Y,X) minimal pairs, bit Y*8+X
struct B{int c[3];int T[3];u64 R;bool operator<(const B&o)const{return tie(c[0],c[1],c[2],T[0],T[1],T[2],R)<tie(o.c[0],o.c[1],o.c[2],o.T[0],o.T[1],o.T[2],o.R);}};
u64 supm[64];
u64 redu(u64 R){u64 r=0;for(int p=0;p<64;p++)if(R>>p&1){bool ok=true;for(int q=0;q<64;q++)if(q!=p&&(R>>q&1)&&(q&p)==q)ok=false;if(ok)r|=1ull<<p;}return r;}
bool domR(u64 g,u64 b){ // g at least as good as b: each pair in g contains a pair of b
 for(int p=0;p<64;p++)if(g>>p&1){bool ok=false;for(int q=0;q<64;q++)if((b>>q&1)&&(q&p)==q){ok=true;break;}if(!ok)return false;}return true;}
bool dom(const B&g,const B&b){for(int i=0;i<3;i++)if(g.c[i]!=b.c[i]||(b.T[i]&~g.T[i]))return false;return domR(g.R,b.R);}
struct Sk{int k;vector<array<int,2>> nb[3];/*unused*/ int to[16][3][2];/* slot i leg j -> (slot',leg') or (-1,outer leg)*/ };
Sk mk(int n,vector<pair<int,int>> E,int rem){Sk s;s.k=n-1;vector<int> id(n);int t=0;for(int i=0;i<n;i++)id[i]=i==rem?-1:t++;vector<int>cnt(n,0);
 for(auto&e:E){int a=e.first,b=e.second;int ja=cnt[a]++,jb=cnt[b]++;if(a!=rem){s.to[id[a]][ja][0]=id[b];s.to[id[a]][ja][1]=jb;}if(b!=rem){s.to[id[b]][jb][0]=id[a];s.to[id[b]][jb][1]=ja;}}return s;}
vector<B> maxi;long long tested;
void add(const B&b){for(auto&m:maxi)if(dom(m,b))return;vector<B>n;for(auto&m:maxi)if(!dom(b,m))n.push_back(m);n.push_back(b);maxi=n;}
void evalu(const Sk&s,const vector<const B*>&ch,const int oc[3]){int k=s.k;tested++;
 static int ex[16][3],en[16][3];memset(ex,0,sizeof ex);memset(en,0,sizeof en);
 // ex[i][j]: outer legs reachable after exiting i by j; en[i][j]: outer legs from which entering i at j is reachable
 for(int i=0;i<k;i++)for(int j=0;j<3;j++)if(s.to[i][j][0]<0){ex[i][j]=en[i][j]=1<<s.to[i][j][1];}
 bool chg=true;while(chg){chg=false;for(int i=0;i<k;i++)for(int j=0;j<3;j++)if(s.to[i][j][0]>=0){int a=s.to[i][j][0],b=s.to[i][j][1];int v=0,w=0;
  for(int l=0;l<3;l++){if(ch[a]->T[b]>>l&1)v|=ex[a][l];if(ch[a]->T[l]>>b&1)w|=en[a][l];}
  if(v&~ex[i][j]){ex[i][j]|=v;chg=true;}if(w&~en[i][j]){en[i][j]|=w;chg=true;}}}
 B r;r.R=0;for(int j=0;j<3;j++){r.c[j]=oc[j];r.T[j]=0;}
 for(int i=0;i<k;i++){for(int p=0;p<64;p++)if(ch[i]->R>>p&1){int Y=0,X=0;for(int j=0;j<3;j++){if(p>>(3+j)&1)Y|=en[i][j];if(p>>j&1)X|=ex[i][j];}if(!Y||!X)return;r.R|=1ull<<(Y*8+X);}
  for(int j=0;j<3;j++)if(s.to[i][j][0]<0){int o=s.to[i][j][1];for(int l=0;l<3;l++)if(ch[i]->T[j]>>l&1)r.T[o]|=ex[i][l];}}
 for(int o=0;o<3;o++)r.T[o]&=~(1<<o);r.R=redu(r.R);add(r);}
vector<B> compose(const Sk&s,const vector<vector<B>>&beh){maxi.clear();tested=0;int k=s.k;
 vector<vector<int>> col(k,vector<int>(3,-1));vector<const B*>ch(k);int oc[3]={-1,-1,-1};bool first=true;
 vector<map<array<int,3>,vector<const B*>>> ix(k);
 for(int i=0;i<k;i++)for(auto&b:beh[i])ix[i][{b.c[0],b.c[1],b.c[2]}].push_back(&b);
 function<void(int)> rec=[&](int i){if(i==k){evalu(s,ch,oc);return;}
  for(auto&kv:ix[i]){bool ok=true;for(int j=0;j<3;j++)if(col[i][j]>=0&&col[i][j]!=kv.first[j])ok=false;if(!ok)continue;
   if(i==0&&kv.first[0]!=0)continue; // colour rotation; restored below
   vector<int> sv=col[i];vector<int> setj;for(int j=0;j<3;j++)if(col[i][j]<0){setj.push_back(j);col[i][j]=kv.first[j];if(s.to[i][j][0]>=0)col[s.to[i][j][0]][s.to[i][j][1]]=kv.first[j];else oc[s.to[i][j][1]]=kv.first[j];}
   for(auto*b:kv.second){ch[i]=b;rec(i+1);}
   for(int j:setj){col[i][j]=-1;if(s.to[i][j][0]>=0)col[s.to[i][j][0]][s.to[i][j][1]]=-1;}
  }};
 rec(0);
 vector<B> all=maxi;for(auto b:maxi)for(int r=1;r<3;r++){B q=b;for(int j=0;j<3;j++)q.c[j]=(b.c[j]+r)%3;all.push_back(q);}
 maxi.clear();for(auto&b:all)add(b);sort(maxi.begin(),maxi.end());return maxi;}
void show(const vector<B>&v,bool full){printf("  %zu behaviours (x3 rotations)\n",v.size());if(full)for(auto&b:v)if(b.c[0]==0){printf("   c%d%d%d T %d %d %d  R:",b.c[0],b.c[1],b.c[2],b.T[0],b.T[1],b.T[2]);for(int p=0;p<64;p++)if(b.R>>p&1)printf(" (%d,%d)",p>>3,p&7);puts("");}}
int main(int ac,char**av){
 map<string,Sk> S;S["K4"]=mk(4,{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}},0);
 {vector<pair<int,int>>e;for(int i=0;i<3;i++)for(int j=3;j<6;j++)e.push_back({i,j});S["K33"]=mk(6,e,0);}
 S["PR"]=mk(6,{{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5}},0);
 S["Q3"]=mk(8,{{0,1},{1,3},{3,2},{2,0},{4,5},{5,7},{7,6},{6,4},{0,4},{1,5},{2,6},{3,7}},0);
 {vector<pair<int,int>>e;for(int i=0;i<5;i++){e.push_back({i,(i+1)%5});e.push_back({i,i+5});e.push_back({5+i,5+(i+2)%5});}S["PET"]=mk(10,e,0);}
 vector<B> V;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){B x;int q[3]={a,b,c};for(int j=0;j<3;j++){x.c[j]=q[j];x.T[j]=0;for(int l=0;l<3;l++)if(l!=j&&q[l]==(q[j]+1)%3)x.T[j]|=1<<l;}x.R=1ull<<63;V.push_back(x);}
 vector<B> cur=V;show(cur,false);
 for(int a=1;a<ac;a++){auto&s=S.at(av[a]);vector<vector<B>> bh(s.k,cur);cur=compose(s,bh);printf("%s tested %lld\n",av[a],tested);show(cur,cur.size()<150);fflush(stdout);}
}
