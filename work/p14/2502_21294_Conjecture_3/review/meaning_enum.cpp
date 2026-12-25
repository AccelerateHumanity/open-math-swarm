// Exhaustive labelled check, independent of enumerate_small.py. Usage: meaning_enum n [m]
// b1 = E - rank d1 - rank d2, both ranks by Gaussian elimination mod p=3.
#include <bits/stdc++.h>
using namespace std; const int P=3;
int rk(vector<vector<signed char>>&M){int r=0;if(M.empty())return 0;int R=M.size(),C=M[0].size();
 for(int c=0;c<C&&r<R;c++){int i=r;while(i<R&&!M[i][c])i++;if(i==R)continue;swap(M[i],M[r]);int inv=M[r][c];
  for(int t=c;t<C;t++)M[r][t]=M[r][t]*inv%P;
  for(int k=r+1;k<R;k++)if(int f=M[k][c])for(int t=c;t<C;t++)M[k][t]=(M[k][t]+(P-f)*M[r][t])%P;r++;}return r;}
int main(int a,char**v){int n=atoi(v[1]),only=a>2?atoi(v[2]):-1,N=n*(n-1)/2;vector<pair<int,int>>E;vector<vector<int>>id(n,vector<int>(n));
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=E.size();E.push_back({i,j});}
 map<int,array<long,3>>B;
 for(long g=0;g<(1L<<N);g++){int m=__builtin_popcountl(g);if(only>=0&&m!=only)continue;
  vector<vector<signed char>>d1,d2;
  for(int e=0;e<N;e++)if(g>>e&1){vector<signed char>r(n);r[E[e].first]=2;r[E[e].second]=1;d1.push_back(r);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g>>id[i][j]&1)for(int k=j+1;k<n;k++)if((g>>id[i][k]&1)&&(g>>id[j][k]&1)){vector<signed char>r(N);r[id[i][j]]=1;r[id[j][k]]=1;r[id[i][k]]=2;d2.push_back(r);}
  int b=m-rk(d1)-rk(d2);
  int s=n?1:0;for(int t=0;t<n;t++)for(int i=0;i<n;i++)if(s>>i&1)for(int j=0;j<n;j++)if(j!=i&&!(g>>id[min(i,j)][max(i,j)]&1))s|=1<<j;
  bool split=s!=(1<<n)-1;
  auto it=B.find(m);if(it==B.end()||b>it->second[0])B[m]={b,0,0};if(b==B[m][0]){B[m][1]++;if(!split)B[m][2]++;}}
 for(auto&[m,x]:B)printf("n=%d m=%d max=%ld labelled_maximisers=%ld nonsplit=%ld%s%s\n",n,m,x[0],x[1],x[2],x[2]?" FAILS":"",(4*m>=n*n)?" [m>=n^2/4]":"");}
