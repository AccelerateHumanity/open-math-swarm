// For all forests S on m nodes, all multiplicity patterns J, all a<=b in Q=D_S(lambda) (embedded in S_m, order: decreasing=min):
// F={x<=b : phi(x)=a}, phi(x)=largest element of Q below x.  c=sum_{x in F}(-1)^{l(x)-l(a)} (=+-mu_Q(a,b)).
// atoms of F split in L (S-violating swaps) and R (equal value swaps).  Tests:
//  T1 c == signed count of independent sets of the conflict graph (edge = no common upper bound in F)
//  T2 no edges inside L or inside R ; T3 every independent set has a common upper bound in F (flag)
//  T4 conflict graph: induced cycles of length>=6
#include <bits/stdc++.h>
using namespace std; typedef bitset<5040> B;
int m;vector<vector<int>>P;vector<int>len;vector<B>up,dn;
int main(int c,char**v){m=atoi(v[1]);vector<int>p(m);iota(p.begin(),p.end(),0);do P.push_back(p);while(next_permutation(p.begin(),p.end()));int N=P.size();len.assign(N,0);
 vector<vector<int>>R(N,vector<int>(m*m));
 for(int i=0;i<N;i++){for(int x=0;x<m;x++)for(int y=x+1;y<m;y++)len[i]+=P[i][x]<P[i][y];
  for(int n=1;n<m;n++)for(int t=1;t<m;t++){int k=0;for(int j=0;j<n;j++)k+=P[i][j]>=t;R[i][n*m+t]=k;}}
 up.resize(N);dn.resize(N);for(int i=0;i<N;i++)for(int j=0;j<N;j++){bool ok=len[i]<=len[j];for(int k=0;k<m*m&&ok;k++)ok=R[i][k]>=R[j][k];if(ok){up[i][j]=1;dn[j][i]=1;}}
 vector<int>ord(N);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int x,int y){return len[x]>len[y];});
 vector<vector<int>>For;vector<int>a(m);function<void(int)>rec=[&](int j){if(j==m){For.push_back(a);return;}int k=j;while(1){a[j]=k;rec(j+1);if(!k)break;k=a[k-1];}};rec(0);
 long pairs=0,t1=0,t2=0,t3=0,both=0;map<int,long>hist;map<string,long>cyc;int shown=0;map<int,long>mxedge;
 for(auto&A:For)for(int J=0;J<(1<<(m-1));J++){ // bit t-1 set: values t-1,t equal
  vector<int>Q;B q;for(int i=0;i<N;i++){bool ok=true;for(int j=0;j<m&&ok;j++)for(int k=A[j];k<j;k++)if(P[i][k]<P[i][j]){ok=false;break;}
   if(ok){vector<int>pos(m);for(int j=0;j<m;j++)pos[P[i][j]]=j;for(int t=1;t<m;t++)if(J>>(t-1)&1&&pos[t]>pos[t-1])ok=false;}
   if(ok){Q.push_back(i);q[i]=1;}}
  vector<B>fib(N);for(int x=0;x<N;x++){B z=dn[x]&q;int best=-1;for(int i=z._Find_first();i<N;i=z._Find_next(i))if(best<0||len[i]>len[best])best=i;if(best<0||(z&~dn[best]).any()){puts("phi fail");return 1;}fib[best][x]=1;}
  for(int x:Q){vector<int>at;vector<int>ty;for(int y=fib[x]._Find_first();y<N;y=fib[x]._Find_next(y))if(len[y]==len[x]+1){at.push_back(y);
     int i=0;while(P[y][i]==P[x][i])i++;int j=m-1;while(P[y][j]==P[x][j])j--;int t=0;if(i>=A[j])t|=1;{int lo=min(P[x][i],P[x][j]),hi=max(P[x][i],P[x][j]);bool e=true;for(int s=lo+1;s<=hi;s++)if(!(J>>(s-1)&1))e=false;if(e)t|=2;}ty.push_back(t);}
   for(int b:Q)if(up[x][b]){pairs++;B F=fib[x]&dn[b];int s=0;for(int y=F._Find_first();y<N;y=F._Find_next(y))s+=(len[y]-len[x])&1?-1:1;hist[s]++;
    vector<int>g,ti;for(size_t k=0;k<at.size();k++)if(F[at[k]]){g.push_back(at[k]);ti.push_back(ty[k]);}int k=g.size();vector<int>E(k);int ne=0;
    for(int i=0;i<k;i++)for(int j=0;j<i;j++)if((up[g[i]]&up[g[j]]&F).none()){E[i]|=1<<j;E[j]|=1<<i;ne++;if(ti[i]&ti[j])t2++;}
    int cn=0;bool flag=true;for(int M=0;M<(1<<k);M++){bool ind=true;for(int i=0;i<k&&ind;i++)if(M>>i&1&&E[i]&M)ind=false;if(!ind)continue;cn+=__builtin_popcount(M)&1?-1:1;B z=F;for(int i=0;i<k;i++)if(M>>i&1)z&=up[g[i]];if(z.none())flag=false;}
    if(!flag)t3++;mxedge[ne]++;
    if(cn!=s){t1++;if(shown++<5){printf("T1 fail S:");for(int z:A)printf("%d",z);printf(" J=%d a=",J);for(int z:P[x])printf("%d",z);printf(" b=");for(int z:P[b])printf("%d",z);printf(" c=%d N=%d k=%d ne=%d\n",s,cn,k,ne);}}
    // induced cycles >=5
    for(int M=0;M<(1<<k);M++){int pc=__builtin_popcount(M);if(pc<5)continue;bool ok=true;for(int i=0;i<k&&ok;i++)if(M>>i&1&&__builtin_popcount(E[i]&M)!=2)ok=false;if(!ok)continue;int s0=M&-M,o;do{o=s0;for(int i=0;i<k;i++)if(s0>>i&1)s0|=E[i]&M;}while(s0!=o);if(s0==M)cyc["C"+to_string(pc)]++;}
   }}}
 printf("m=%d pairs=%ld T1fail=%ld T2fail=%ld T3fail=%ld\n",m,pairs,t1,t2,t3);for(auto&h:hist)printf(" c=%d:%ld",h.first,h.second);puts("");for(auto&h:mxedge)printf(" edges%d:%ld",h.first,h.second);puts("");for(auto&h:cyc)printf(" induced %s:%ld",h.first.c_str(),h.second);puts("");}
