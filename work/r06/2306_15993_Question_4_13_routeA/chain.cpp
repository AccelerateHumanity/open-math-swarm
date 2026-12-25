// Local search: peak-pit domains, maximal, in which 0>1>...>r-1 is a fixed chain. Cost: weighted number of crossing pairs of classes.
#include "common.h"
mt19937_64 rng; int n,r; int tp[20][20][20],bt[20][20][20];
void s3(int&a,int&b,int&c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);}
bool bad3(int t,int b){return __builtin_popcount(t)==3&&__builtin_popcount(b)==3;}
int sq[20],ps; int con; bool nn; V found; long nd,lim;
bool okp(int v,U used,bool&chg){for(int i=0;i<ps;i++)for(int w=0;w<n;w++)if(w!=v&&!(used>>w&1)){int a=sq[i],b=v,c=w;s3(a,b,c);int t=tp[a][b][c]|1<<sq[i],o=bt[a][b][c]|1<<w;if(bad3(t,o))return false;if(t!=tp[a][b][c]||o!=bt[a][b][c])chg=true;}return true;}
bool dfs(U used,bool chg){ if(++nd>lim)return false; if(ps==n){if(nn&&!chg)return false;found.assign(sq,sq+n);return true;}
 int c[20],m=0;for(int v=0;v<n;v++)if(!(used>>v&1)){if(con<0){if(v>0&&v<r&&!(used>>(v-1)&1))continue;}else if(v==con-1&&!(used>>con&1))continue;c[m++]=v;}
 shuffle(c,c+m,rng);for(int i=0;i<m;i++){bool g=chg;if(!okp(c[i],used,g))continue;sq[ps++]=c[i];bool x=dfs(used|1u<<c[i],g);ps--;if(x)return true;}return false;}
void add(const V&p){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int a=p[i],b=p[j],c=p[k];s3(a,b,c);tp[a][b][c]|=1<<p[i];bt[a][b][c]|=1<<p[k];}}
int main(int c,char**A){n=atoi(A[1]);r=atoi(A[2]);double T=atof(A[3]);rng.seed(atoi(A[4]));int w1=atoi(A[5]),stl=atoi(A[6]);auto t0=clock();auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;};
 vector<pair<int,int>> prs;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)prs.push_back({i,j});
 lim=3000000; long tries=0,okc=0; int gbest=1e9;
 auto regrow=[&](const Dom&seed,Dom&out)->int{ tries++; memset(tp,0,sizeof tp);memset(bt,0,sizeof bt);for(auto&p:seed)add(p);con=-1;nn=true;
  for(;;){ps=0;nd=0;if(!dfs(0,false)){if(nd>lim)return 1e9;break;}add(found);}
  nn=false;for(int i=1;i<r;i++){con=i;ps=0;nd=0;if(dfs(0,false)||nd>lim)return 1e9;}
  Laws L(n);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){int e[3]={a,b,d};for(int k=0;k<3;k++){if(!(tp[a][b][d]>>e[k]&1)){L.add(a,b,d,2*k);break;}if(!(bt[a][b][d]>>e[k]&1)){L.add(a,b,d,2*k+1);break;}}}
  Enum E(L,400,1000000);if(E.over)return 1e9;out=E.D;okc++;
  vector<bitset<400>> h(prs.size());bitset<400> full;for(size_t i=0;i<out.size();i++){full[i]=1;int q[20];for(int j=0;j<n;j++)q[out[i][j]]=j;for(size_t k=0;k<prs.size();k++)h[k][i]=q[prs[k].first]<q[prs[k].second];}
  int cost=0;for(size_t i=0;i<prs.size();i++)for(size_t j=i+1;j<prs.size();j++){auto&x=h[i];auto&y=h[j];if((x&y).any()&&(x&~y).any()&&(~x&full&y).any()&&(~x&~y&full).any()){bool fi=prs[i].first<r,fj=prs[j].first<r;cost+=(fi&&fj&&prs[i].first!=prs[j].first)?w1:1;}}
  return cost;};
 while(el()<T){Dom cur;int cc=1e9;while(cc>=1e9&&el()<T){Dom s;V p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);V pos;for(int i=0;i<n;i++)if(p[i]<r)pos.push_back(i);for(int i=0;i<r;i++)p[pos[i]]=i;s.push_back(p);cc=regrow(s,cur);}
  if(cc>=1e9)break; int stale=0;while(stale<stl&&el()<T){Dom s;int k=2+rng()%8;for(int i=0;i<k;i++)s.push_back(cur[rng()%cur.size()]);Dom o;int c2=regrow(s,o);if(c2<cc)stale=0;else stale++;if(c2<=cc+(rng()%30==0?2:0)&&c2<1e9){cur=o;cc=c2;if(cc<gbest){gbest=cc;int gp=(int)cur.size()-n*(n-1)/2-1;printf("cost %d size %zu gap %d fixed %d\n",cc,cur.size(),gp,fixedp(cur));pr(cur);fflush(stdout);}}}}
 printf("tries %ld ok %ld best %d\n",tries,okc,gbest);}
