// every X in {0,1}^5 up to symmetry of the first 4 coords: X=(X0,X1). W=h^(5/2). certify tour <= 2*5^(5/2)
#include <bits/stdc++.h>
using namespace std; static float P[65536][16][16]; int main(){ double w[6];for(int h=0;h<6;h++)w[h]=pow(h,2.5); const double B=2*w[5]+1e-3; const float INF=1e9;
 for(int S=0;S<65536;S++)for(int u=0;u<16;u++)for(int v=0;v<16;v++){P[S][u][v]=INF; if(!(S>>u&1)||!(S>>v&1))continue; if(S==(1<<u)&&u==v){P[S][u][v]=0;continue;} if(u==v)continue;int R=S^(1<<v);
   for(int t=0;t<16;t++)if(R>>t&1&&P[R][u][t]<INF)P[S][u][v]=min(P[S][u][v],(float)(P[R][u][t]+w[__builtin_popcount(t^v)]));}
 vector<char> seen(65536,0);vector<int> rep;int per[4]={0,1,2,3};vector<array<int,16>> G;
 do for(int m=0;m<16;m++){array<int,16>g;for(int x=0;x<16;x++){int y=0;for(int i=0;i<4;i++)if(x>>i&1)y|=1<<per[i];g[x]=y^m;}G.push_back(g);}while(next_permutation(per,per+4));
 for(int S=0;S<65536;S++)if(!seen[S]){rep.push_back(S);for(auto&g:G){int T=0;for(int x=0;x<16;x++)if(S>>x&1)T|=1<<g[x];seen[T]=1;}}
 printf("group %zu classes %zu\n",G.size(),rep.size());
 auto tour=[&](int S){double b=INF;for(int u=0;u<16;u++)for(int v=0;v<16;v++)if(P[S][u][v]<INF)b=min(b,(double)P[S][u][v]+w[__builtin_popcount(u^v)]);return S?b:0.;};
 double tm=0;for(int S=1;S<65536;S++)tm=max(tm,tour(S));printf("max tour within one 4-face %.4f\n",tm);
 long fail=0,c=0;double worst=0;int near=0;
 for(int S:rep)if(S)for(int T=1;T<65536;T++){c++;double b=INF;
   for(int u=0;u<16&&b>100;u++)if(S>>u&1)for(int v=0;v<16&&b>100;v++)if(P[S][u][v]<INF)for(int x=0;x<16&&b>100;x++)if(T>>x&1)for(int y=0;y<16;y++)if(P[T][x][y]<INF)
     b=min(b,P[S][u][v]+P[T][x][y]+w[1+__builtin_popcount(u^x)]+w[1+__builtin_popcount(v^y)]);
   if(b>100){near++;worst=max(worst,b);} if(b>B)fail++;}
 printf("pairs %ld, not certified <=100: %d, max of those %.5f, bound %.5f, failures %ld\n",c,near,worst,2*w[5],fail);}
