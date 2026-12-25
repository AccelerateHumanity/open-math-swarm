#include <bits/stdc++.h>
#include <random>
using namespace std;typedef long long ll;typedef array<int,6> Q;
static const int I[6]={0,0,0,1,1,2},J[6]={1,2,3,2,3,3};
static ll ht(const Q&v){ll m=0;for(int x:v)m=max<ll>(m,abs(x));return m;}
bool mut(const Q&v,int k,Q&w){ll b[4][4]={};for(int i=0;i<6;i++){b[I[i]][J[i]]=v[i];b[J[i]][I[i]]=-v[i];}
 for(int i=0;i<6;i++){int a=I[i],c=J[i];if(a==k||c==k)w[i]=-v[i];else{ll x=b[a][k],y=b[k][c];ll z=v[i]+((x>0&&y>0)?x*y:(x<0&&y<0)?-x*y:0);if(llabs(z)>1000000)return false;w[i]=z;}}return true;}
bool acyc(const Q&v){int b[4][4]={};for(int i=0;i<6;i++){b[I[i]][J[i]]=v[i];b[J[i]][I[i]]=-v[i];}
 int al=15;for(int r=0;r<4;r++){bool f=false;for(int i=0;i<4&&!f;i++)if(al>>i&1){bool s=true;for(int j=0;j<4;j++)if((al>>j&1)&&b[j][i]>0)s=false;if(s){al&=~(1<<i);f=true;}}if(!f)return false;}return true;}
int main(int c,char**a){mt19937_64 g(atoi(a[1]));int T=atoi(a[2]);ll done=0,cap=0,maxc=0;
 set<Q> seen;
 for(int t=0;t<T;t++){Q v;int p[4]={0,1,2,3};shuffle(p,p+4,g);int M=(int[]){2,3,5,12,40}[g()%5];
  for(int i=0;i<6;i++){int r=g()%4;int x=r==0?0:r==1?1:r==2?(int)(g()%3):(int)(g()%(M+1));v[i]=p[I[i]]<p[J[i]]?x:-x;}
  int len=2+g()%14,last=-1;Q w;
  for(int s=0;s<len;s++){int k=g()%4;if(k==last)k=(k+1)%4;if(!mut(v,k,w))break;if(ht(w)>3000)continue;v=w;last=k;
   if(acyc(v)||!seen.insert(v).second)continue;
   ll h=ht(v);done++;set<Q>S{v};deque<Q>D{v};bool ok=false,capd=false;
   while(!D.empty()&&!ok){Q u=D.front();D.pop_front();Q x;for(int k2=0;k2<4;k2++){if(!mut(u,k2,x)||ht(x)>h)continue;if(acyc(x)){ok=true;break;}if(S.insert(x).second)D.push_back(x);}if(S.size()>200000){capd=true;break;}}
   maxc=max<ll>(maxc,S.size());
   if(capd)cap++;else if(!ok){printf("CEX");for(int x:v)printf(" %d",x);printf(" comp %zu\n",S.size());fflush(stdout);}
  }}
 printf("tested %lld capped %lld maxsearch %lld\n",done,cap,maxc);}
