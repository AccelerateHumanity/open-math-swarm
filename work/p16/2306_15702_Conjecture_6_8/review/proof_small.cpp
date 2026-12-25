// Independent search: reads graph6 (n<=62), counts connected NT-balanced graphs and those not ultra NT-balanced.
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main(){string g;long tot=0,nt=0,bad=0;
 while(getline(cin,g)){int n=g[0]-63;vector<vector<int>>d(n,vector<int>(n,99));int p=0;
  for(int j=0;j<n;j++){d[j][j]=0;for(int i=0;i<j;i++,p++)if((g[1+p/6]-63)>>(5-p%6)&1)d[i][j]=d[j][i]=1;}
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(d[i][k]+d[k][j]<d[i][j])d[i][j]=d[i][k]+d[k][j];
  tot++;bool ok=true,ul=true;
  for(int u=0;ok&&u<n;u++)for(int v=u+1;ok&&v<n;v++)for(int a=0;a<n;a++){int c=0;for(int x=0;x<n;x++)c+=(d[x][u]<a+d[x][v])-(d[x][v]<a+d[x][u]);
    if(c){ if(a==0){ok=false;break;} ul=false;}}
  if(ok){nt++;if(!ul){bad++;puts(g.c_str());}}}
 fprintf(stderr,"graphs %ld NT-balanced %ld not ultra %ld\n",tot,nt,bad);}
