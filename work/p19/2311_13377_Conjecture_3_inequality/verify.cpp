// Reads strong tournaments from nauty-gentourng (ascii upper triangle, '1' at (i,j), i<j, means i->j).
// For each T: diameter d (all-pairs BFS), s_k = number of strongly connected induced subtournaments of order k
// (computed by DP over subsets: |S|>=4 strong iff some w in S has S-w strong and w has an in- and an out-neighbour in S-w;
//  |S|=3 strong iff cyclic triple).  Since every strong tournament has a Hamiltonian cycle (Camion), c_k(T) >= s_k(T).
// Checks s_{n-h}(T) >= C(n-d+1,h) for 3<=d, 1<=h, 2h<=n-d+1 (h=0 trivial). Prints minima of s_{n-h} per (d,h).
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; typedef long long ll;
int main(int argc,char**argv){int n=atoi(argv[1]);U F=(1u<<n)-1;string line;
 vector<U> bysize;for(int k=3;k<=n;k++)for(U S=0;S<=F;S++)if(__builtin_popcount(S)==k)bysize.push_back(S);
 vector<char> st(F+1,0);ll C[20][20]={{0}};for(int i=0;i<20;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 ll mn[20][20];for(auto&r:mn)for(auto&x:r)x=LLONG_MAX;ll cnt[20]={0},viol=0,total=0;
 while(getline(cin,line)){if(line.size()<(size_t)n*(n-1)/2)continue;U o[20]={0};int p=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(line[p++]=='1')o[i]|=1u<<j;else o[j]|=1u<<i;}
  int d=0;for(int s=0;s<n;s++){U R=1u<<s,f=R;int k=0;while(R!=F){U g=0;for(U t=f;t;t&=t-1)g|=o[__builtin_ctz(t)];f=g&~R;if(!f){k=99;break;}R|=f;k++;}d=max(d,k);}
  if(d>=99){fprintf(stderr,"not strong\n");return 1;}
  total++;cnt[d]++;int s[20]={0};
  for(U S:bysize){int k=__builtin_popcount(S);char r=0;
   if(k==3){r=1;for(U a=S;a;a&=a-1)if(__builtin_popcount(o[__builtin_ctz(a)]&S)!=1)r=0;}
   else for(U a=S;a;a&=a-1){int w=__builtin_ctz(a);U T=S&~(1u<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}
   st[S]=r;if(r)s[k]++;}
  for(int h=0;h<=n-3;h++){mn[d][h]=min(mn[d][h],(ll)s[n-h]);int m=n-d+1;if(d>=3&&2*h<=m&&s[n-h]<C[m][h]){viol++;printf("VIOLATION d=%d h=%d s=%d bound=%lld: %s\n",d,h,s[n-h],C[m][h],line.c_str());}}
 }
 printf("n=%d strong tournaments read=%lld violations=%lld\n",n,total,viol);
 for(int d=2;d<n;d++)if(cnt[d]){printf(" d=%d count=%lld m=%d:",d,cnt[d],n-d+1);for(int h=1;h<=n-3;h++)printf(" h%d:%lld/%lld%s",h,mn[d][h],C[n-d+1][h],2*h<=n-d+1?"*":"");puts("");}
}
