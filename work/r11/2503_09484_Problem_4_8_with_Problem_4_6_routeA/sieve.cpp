// spiders S(1,a,b,c), a>=b>=c>=2 : kill by types (d^m, specials); print survivors
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
// packing: choose the part containing the centre (centre part chosen last): remaining parts into bins a,b,c,1
static bool place(int*sp,int k,int i,int*cap,int d,ll need){ // specials i.. into bins or as centre (cap[4]=centre used flag)
  if(i==k){ ll t=0; for(int j=0;j<4;j++) t+=cap[j]/d; return t>=need-(cap[4]?0:1) && (cap[4]||need>=1); }
  for(int j=0;j<4;j++){ if(cap[j]>=sp[i]){cap[j]-=sp[i]; bool r=place(sp,k,i+1,cap,d,need); cap[j]+=sp[i]; if(r) return true;} }
  if(!cap[4]){cap[4]=1; bool r=place(sp,k,i+1,cap,d,need); cap[4]=0; if(r) return true;}
  return false;}
static bool feas(int a,int b,int c,int d,ll m,int*sp,int k){int cap[5]={a,b,c,1,0};return place(sp,k,0,cap,d,m);}
int main(int ac,char**av){int N0=atoi(av[1]),N=atoi(av[2]);bool full=ac>3; ll surv=0,tot=0,s1=0;map<int,ll> byd;
 for(int n=N0;n<=N;n++) for(int c=2;;c++){ int b0=full?c:max(c,((c+1)*(c+1))/2); if(2*b0+c+2>n)break;
  for(int b=b0;2*b+c+2<=n;b++){int a=n-2-b-c; tot++; bool dead=false;int kd=0;
   for(int d=2;d<=n&&!dead;d++){int m=n/d,r=n%d;int sp[3]; sp[0]=r;
     if(!feas(a,b,c,d,m,sp,r?1:0))dead=true; else if(r&&m>=1){sp[0]=r+d; if(!feas(a,b,c,d,m-1,sp,1))dead=true;} kd=d;}
   if(dead){byd[kd]++;continue;} s1++;
   for(int d=2;d<=n&&!dead;d++) for(int x=1;x<=min(n,3*d)&&!dead;x++){ for(int y=1;y<=x&&x+y<=n&&y<=d;y++) if((n-x-y)%d==0){int sp[2]={x,y}; if(!feas(a,b,c,d,(n-x-y)/d,sp,2)){dead=true;break;}}}
   if(dead)continue;
   for(int d=2;d<=n/2&&!dead;d++)for(int x=1;x<=min(n,2*d+2)&&!dead;x++)for(int y=1;y<=x&&!dead;y++)for(int z=1;z<=y&&x+y+z<=n;z++)if((n-x-y-z)%d==0){int sp[3]={x,y,z};if(!feas(a,b,c,d,(n-x-y-z)/d,sp,3)){dead=true;break;}}
   if(dead)continue;
   surv++; printf("SURV n=%d a=%d b=%d c=%d\n",n,a,b,c); fflush(stdout);}}
 printf("tot %lld stage1surv %lld surv %lld; max d used %d\n",tot,s1,surv,byd.empty()?0:byd.rbegin()->first);
 int k=0;for(auto&p:byd)if(k++<60)printf("%d:%lld ",p.first,p.second);puts("");}
