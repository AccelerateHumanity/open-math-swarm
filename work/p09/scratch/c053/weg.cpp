#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U B[32];
int best; void clq(U P,int s){ if(s>best)best=s; while(P){ if(s+__builtin_popcount(P)<=best)return; int v=__builtin_ctz(P); P&=P-1; clq(P&B[v],s+1);} }
int col[32]; 
bool colr(int done,int used,int K){ if(done==n)return true; int bv=-1,bs=-1; for(int v=0;v<n;v++)if(col[v]<0){ U m=0; for(U x=B[v];x;x&=x-1){int w=__builtin_ctz(x); if(col[w]>=0)m|=1u<<col[w];} int s=__builtin_popcount(m)*64+__builtin_popcount(B[v]); if(s>bs){bs=s;bv=v;} }
 U m=0; for(U x=B[bv];x;x&=x-1){int w=__builtin_ctz(x); if(col[w]>=0)m|=1u<<col[w];}
 for(int c=0;c<min(used+1,K);c++)if(!(m>>c&1)){col[bv]=c; if(colr(done+1,max(used,c+1),K))return true; col[bv]=-1;} return false;}
int main(int argc,char**argv){ // reads g6; prints minimal lambda for (k,N) by omega and chi
 static double mo[8][33],mc[8][33]; static string so[8][33],sc[8][33]; for(auto&r:mo)for(auto&x:r)x=99; for(auto&r:mc)for(auto&x:r)x=99;
 double lim=atof(argv[1]); string s; long cnt=0;
 while(getline(cin,s)){ n=s[0]-63; U A[32]={0}; int p=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++,p++) if((s[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}
  vector<double>x(n,1),y(n); double l=0; for(int it=0;it<400;it++){double nn=0; for(int i=0;i<n;i++){double t=x[i]; for(U z=A[i];z;z&=z-1)t+=x[__builtin_ctz(z)]; y[i]=t; nn=max(nn,t);} double ol=l; l=nn-1; for(int i=0;i<n;i++)x[i]=y[i]/nn; if(it>30&&fabs(ol-l)<1e-11)break;}
  if(l>lim)continue; cnt++;
  U C[32]; memcpy(C,A,sizeof A); 
  for(int k=2;k<=7;k++){ U D[32]; for(int i=0;i<n;i++){U t=C[i]|1u<<i; for(U z=C[i];z;z&=z-1)t|=A[__builtin_ctz(z)]; D[i]=t&~(1u<<i);} memcpy(C,D,sizeof D); memcpy(B,D,sizeof D);
   best=0; clq(n==32?~0u:(1u<<n)-1,0); int w=best; for(int N=1;N<=w;N++)if(l<mo[k][N]-1e-9){mo[k][N]=l;so[k][N]=s;}
   int ch=w; while(true){ bool need=false; if(ch+1<=n && l<mc[k][ch+1]-1e-9 )need=true; if(!need)break; fill(col,col+n,-1); if(colr(0,0,ch))break; ch++; }
   for(int N=1;N<=ch;N++)if(l<mc[k][N]-1e-9){mc[k][N]=l;sc[k][N]=s;}
   if(w==n)break;
  }}
 for(int k=2;k<=7;k++)for(int N=2;N<33;N++)if(mc[k][N]<98)printf("%d %d %.6f %.6f %s %s\n",k,N,mo[k][N],mc[k][N],so[k][N].c_str(),sc[k][N].c_str());
 cerr<<cnt<<"\n";}
