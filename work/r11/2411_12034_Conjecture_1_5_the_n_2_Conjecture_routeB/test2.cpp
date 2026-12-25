// token process. For poset P, minimal x0, token order of others: T = process with x0 inert, R = x0 inserted at time k.
// Check: (E) T final z > x0 => R final == x0. (F) support relation, (G) R(t)<=T(t) for all remaining tokens
#include <bits/stdc++.h>
using namespace std; int n; bool lt[12][12]; mt19937 rng;
void rem(vector<int>&at,int v){ // remove token at position v; at[p]=token or 0
  while(1){int b=-1;for(int u=0;u<n;u++)if(lt[v][u]&&at[u]&&(b<0||at[u]<at[b]))b=u; if(b<0){at[v]=0;return;} at[v]=at[b];v=b;}}
int posi(vector<int>&at,int t){for(int i=0;i<n;i++)if(at[i]==t)return i;return -1;}
int main(int c,char**a){rng.seed(atoi(a[1]));long N=atol(a[2]);int nmin=atoi(a[3]),nmax=atoi(a[4]);long E=0,G=0,F=0,H=0,cnt=0,I=0,ends=0;
 while(N--){n=nmin+rng()%(nmax-nmin+1);double p=0.1+0.05*(rng()%10);memset(lt,0,sizeof lt);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)lt[i][j]=(rng()%1000)<1000*p;
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][k]&&lt[k][j])lt[i][j]=1;
  vector<int>pi; for(int i=1;i<n;i++)pi.push_back(i);
  for(int rep=0;rep<20;rep++){vector<int>mins;for(int i=0;i<n;i++){bool m=1;for(int j=0;j<n;j++)if(lt[j][i])m=0;if(m)mins.push_back(i);}
   int x=mins[rng()%mins.size()];shuffle(pi.begin(),pi.end(),rng);
   vector<int>T(n);int q=0;for(int i=0;i<n;i++)T[i]=i==x?0:pi[q++];
   vector<int>T0=T; int k=1+rng()%(n-1); // remove x just before token k
   vector<int>A=T;A[x]=n+5;for(int t=1;t<k;t++)rem(A,posi(A,t)); 
   vector<int>R=A; rem(R,x);cnt++; bool g=1,f=1,h=1,ii=1;
   for(int t=k;;t++){ 
     for(int s=t;s<n;s++){int r=posi(R,s),b=posi(A,s); if(!(r==b||lt[r][b]))g=0; if(lt[x][b]&&!(r==b||lt[r][b]))h=0; if(!lt[x][b]&&r!=b&&lt[b][r])ii=0;}
     for(int i=0;i<n;i++)if(R[i]&&!A[i])f=0;
     if(t==n-1)break; rem(A,posi(A,t));rem(R,posi(R,t));}
   int z=posi(A,n-1),r=posi(R,n-1); if(lt[x][z]&&++ends&&r!=x)E++; if(!lt[x][z]&&r!=z&&r!=x)I++; 
   G+=!g;F+=!f;H+=!h;
  }}
 printf("cases %ld ends %ld | E-fail %ld | support-fail %ld | pointwise-fail %ld | above-x fail %ld | other-end %ld\n",cnt,ends,E,F,G,H,I);}
