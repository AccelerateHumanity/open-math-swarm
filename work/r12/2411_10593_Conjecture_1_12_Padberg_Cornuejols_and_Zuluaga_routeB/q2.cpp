#include "b.h"
// Claim Q: S (k coordinates, r columns) in BB, tour whose L has no 2x2 minor +-2  ==> L TU ?   mode h4: S only H4-free
int k;typedef array<int,2> PR;
bool hasH4(const Mat&B,int nb){int n=B.size();for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){int x=B[a]^B[b],y=B[a]^B[c],z=B[a]^nb;
   for(int s=0;s<2;s++){int q[4]={0,0,0,0};for(int j=0;j<k;j++){int u=x>>j&1,w=y>>j&1,t=z>>j&1;if((u^w^t)==s)q[u|w<<1]=1;}if(q[0]&&q[1]&&q[2]&&q[3])return true;}}return false;}
struct T2{Mat T;int R;vector<int> p,s;vector<PR> rows;long good=0,nontu=0;vector<int> ep,es;
 PR row(int a,int sa,int b,int sb){int A=sa>0?T[a]:~T[a]&((1<<R)-1),B=sb>0?T[b]:~T[b]&((1<<R)-1);return {B&~A,A&~B};} // plus, minus masks
 bool okp(PR x){for(auto&y:rows){bool same=(x[0]&y[0])|(x[1]&y[1]),opp=(x[0]&y[1])|(x[1]&y[0]);if(same&&opp)return false;}return true;}
 void rec(int used){int d=p.size();if(d==k){if(k>2&&p[1]>p[k-1])return;PR x=row(p[k-1],s[k-1],p[0],-1);if(!okp(x))return;good++;if(!check(T,R,p,s)){nontu++;ep=p;es=s;}return;}
  for(int j=0;j<k;j++)if(!(used>>j&1))for(int t=1;t>=-1;t-=2){PR x=row(p[d-1],s[d-1],j,t);if(!okp(x))continue;p.push_back(j);s.push_back(t);rows.push_back(x);rec(used|1<<j);p.pop_back();s.pop_back();rows.pop_back();}}
};
int main(int c,char**v){k=atoi(v[1]);int R=atoi(v[2]);bool h4=c>3;vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){for(int b=1;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end()||hasH4(B,b))continue;Mat N=B;N.push_back(b);if(!h4&&!inBB(N,k))continue;if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  long g=0,bad=0,none=0,bs=0;Mat e;vector<int> ep,es;for(auto&B:nx){T2 t;t.R=r;t.T.assign(k,0);for(int a=0;a<r;a++)for(int i=0;i<k;i++)if(B[a]>>i&1)t.T[i]|=1<<a;t.p={0};t.s={1};t.rec(1);g+=t.good;bad+=t.nontu;none+=!t.good;if(t.nontu){bs++;e=B;ep=t.ep;es=t.es;}}
  printf("k=%d r=%d classes %zu | no 2x2-good tour: %ld | 2x2-good tours %ld, not TU %ld (in %ld classes)",k,r,nx.size(),none,g,bad,bs);if(bs){printf(" ex");for(int b:e)printf(" %d",b);printf(" tour");for(int i=0;i<k;i++)printf(" %d",ep[i]*es[i]);}puts("");fflush(stdout);cur=nx;}}
