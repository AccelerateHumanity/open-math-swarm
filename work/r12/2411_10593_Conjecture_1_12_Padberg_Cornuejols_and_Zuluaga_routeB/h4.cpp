#include "b.h"
// k-tuples as "rows" (each vector length k = the r of the text); vectors pairwise nonparallel; only H4 forbidden (mode 1) or also H6 (mode 2)
// reports claim T: two coordinates which agree up to sign outside <=2 vectors
int k;bool hasH4(const Mat&B,int nb){int n=B.size();for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){ // orthogonal on some 4 coords
   int x=B[a]^B[b],y=B[a]^B[c],z=B[a]^nb; int f=(1<<k)-1;
   // coords classified by (x,y): need 4 coords, one of each class wrt pairs with z making H4
   for(int s=0;s<2;s++){int q[4]={0,0,0,0};for(int j=0;j<k;j++){int u=x>>j&1,w=y>>j&1,t=z>>j&1;if((u^w^t)==s)q[u|w<<1]=1;}if(q[0]&&q[1]&&q[2]&&q[3])return true;}}
  return false;}
int tdist(const Mat&B){int n=B.size(),best=99;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){int d=0;for(int b:B)d+=(b>>i^b>>j)&1;best=min(best,min(d,n-d));}return best;}
int main(int c,char**v){k=atoi(v[1]);int R=atoi(v[2]);vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur)for(int b=1;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end()||hasH4(B,b))continue;Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}
  long bb=0,t1=0,t2=0;Mat e;for(auto&B:nx){bool in=inBB(B,k);bb+=in;int d=tdist(B);if(d>2){if(in)t2++;else t1++;e=B;}}
  printf("coords=%d vectors=%d H4free %zu inBB %ld Tfail(notBB) %ld Tfail(BB) %ld",k,r,nx.size(),bb,t1,t2);for(int b:e)printf(" %d",b);puts("");fflush(stdout);cur=nx;}}
