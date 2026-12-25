#include "b.h"
// For each H4-free S (k coordinates): pairs (i,j) with |D(i,j)|<=2; conflict-free = S + {p+ei,p+ej,q+ei,q+ej} still H4-free
int k;
bool hasH4(const Mat&B,int nb){int n=B.size();for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){int x=B[a]^B[b],y=B[a]^B[c],z=B[a]^nb;
   for(int s=0;s<2;s++){int q[4]={0,0,0,0};for(int j=0;j<k;j++){int u=x>>j&1,w=y>>j&1,t=z>>j&1;if((u^w^t)==s)q[u|w<<1]=1;}if(q[0]&&q[1]&&q[2]&&q[3])return true;}}return false;}
int main(int c,char**v){k=atoi(v[1]);int R=atoi(v[2]);bool bbonly=c>3;int F=(1<<k)-1;auto nm=[&](int b){return (b>>(k-1)&1)?b^F:b;};vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){for(int b=1;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end()||hasH4(B,b))continue;Mat N=B;N.push_back(b);if(bbonly&&!inBB(N,k))continue;if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  long nopair=0,nofree=0,allfree=0,notmax=0;Mat e;
  for(auto&B:nx){int np=0,nf=0;bool mx=true;for(int b=0;b<(1<<(k-1));b++)if(find(B.begin(),B.end(),b)==B.end()&&!hasH4(B,b)){Mat M=B;M.push_back(b);if(!bbonly||inBB(M,k)){mx=false;break;}}
   if(mx&&r<2*k-2)notmax++;
   for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int s=0;s<2;s++){vector<int> d;for(int b:B)if(((b>>i^b>>j)&1)!=s)d.push_back(b);if(d.size()>2)continue;np++;Mat M=B;bool ok=true;
     for(int p:d)for(int t:{i,j}){int x=nm(p^(1<<t));if(find(M.begin(),M.end(),x)!=M.end())continue;if(hasH4(M,x)){ok=false;break;}M.push_back(x);}if(ok&&bbonly&&!inBB(M,k))ok=false;nf+=ok;}
   nopair+=!np;nofree+=!nf;allfree+=np==nf;if(!nf)e=B;}
  printf("k=%d r=%d classes %zu | maximal but small %ld | no T-pair %ld | no conflict-free pair %ld | all pairs free %ld",k,r,nx.size(),notmax,nopair,nofree,allfree);for(int b:e)printf(" %d",b);puts("");fflush(stdout);cur=nx;}}
