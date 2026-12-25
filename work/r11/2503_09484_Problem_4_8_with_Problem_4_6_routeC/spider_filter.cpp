// Spiders S(1,a,b,c), 2<=a<=b<=c.  Test types with two distinct part sizes x<y (n=p*x+q*y): keep those surviving.
#include <bits/stdc++.h>
using namespace std;
typedef vector<pair<int,int>> V;
// realizable? parts x (p copies) y (q copies). centre part in {x,y}; leaf either in the centre part or a part 1.
bool ok(int*L,int x,int p,int y,int q){
  // enumerate (i,j) used on legs a,b (greedy impossible in general: enumerate), rest on c
  for(int s=0;s<2;s++){int P=p-(s==0),Q=q-(s==1);if(P<0||Q<0)continue;int S=s?y:x;
    // leaf as own part requires part of size 1
    for(int lf=0;lf<2;lf++){int PP=P; if(lf){if(x!=1||P<1)continue;PP=P-1;}
      int need=S-1-(lf?0:1); if(need<0)continue; // need = deficiency on three legs
      for(int j1=0;j1*y<=L[0]&&j1<=Q;j1++)for(int i1=0;i1*x+j1*y<=L[0]&&i1<=PP;i1++){int d1=L[0]-i1*x-j1*y;if(d1>need)continue;
       for(int j2=0;j2*y<=L[1]&&j1+j2<=Q;j2++){ // deficiency d2 in [0,need-d1]
         int r=L[1]-j2*y; for(int i2=r/x;i2>=0;i2--){int d2=r-i2*x;if(d1+d2>need)break;if(i1+i2>PP)continue;
           if((PP-i1-i2)*x+(Q-j1-j2)*y<=L[2])return true;}}}
    }}
  return false;}
int main(int c,char**v){int lo=atoi(v[1]),N=atoi(v[2]);int st=c>3?2:1;for(int n=lo;n<=N;n+=st){int cnt=0;
  // sizes order: try small types first
  for(int a=2;3*a<=n-2;a+=st)for(int b=a;a+2*b<=n-2;b+=st){int L[3]={a,b,n-2-a-b};bool g=true;
    for(int y=2;y<n&&g;y++)if(n%y==0&&!ok(L,1,0,y,n/y))g=false;
    for(int y=2;y<n&&g;y++)for(int x=1;x<y&&g;x++)for(int q=(n-1)/y;q>=1;q--)if((n-q*y)%x==0){ if(!ok(L,x,(n-q*y)/x,y,q)){g=false;break;} }
    if(g){cnt++;printf("n=%d S(1,%d,%d,%d)\n",n,a,b,L[2]);}}
  if(n%10==0)fprintf(stderr,"%d %d\n",n,cnt);fflush(stdout);}}
