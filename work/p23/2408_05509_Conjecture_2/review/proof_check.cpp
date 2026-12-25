// Independent recheck: for matrices M over F_p, enumerate all (or random samples), test det(M+P)=0 for all P,
// then check: some P has rank(M+P)=k-1 ; M e=-e or e^T M=-e^T ; entry sum = -k ;
// converse (dichotomy => all singular); and the swap identity at every corank-1 permutation.
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<int>> Mat; int p,k;
int inv(int a){a%=p;for(int b=1;b<p;b++)if(a*b%p==1)return b;abort();}
// returns rank, a kernel vector in v
int rk(Mat A,vector<int>&v){vector<int> piv;int r=0;vector<int> isp(k,-1);
 for(int c=0;c<k&&r<k;c++){int q=r;while(q<k&&!A[q][c])q++;if(q==k)continue;swap(A[q],A[r]);int t=inv(A[r][c]);
  for(int j=0;j<k;j++)A[r][j]=A[r][j]*t%p;for(int i=0;i<k;i++)if(i!=r&&A[i][c]){int f=A[i][c];for(int j=0;j<k;j++)A[i][j]=(A[i][j]+(p-f)*A[r][j])%p;}
  isp[c]=r++;}
 v.assign(k,0);for(int c=0;c<k;c++)if(isp[c]<0){v[c]=1;for(int d=0;d<k;d++)if(isp[d]>=0)v[d]=(p-A[isp[d]][c])%p;break;}
 return r;}
int main(int c,char**a){p=atoi(a[1]);k=atoi(a[2]);long N=1;for(int i=0;i<k*k;i++)N*=p;
 vector<vector<int>> P;vector<int>t(k);iota(t.begin(),t.end(),0);do P.push_back(t);while(next_permutation(t.begin(),t.end()));
 long hyp=0,dich=0,bad=0;Mat M(k,vector<int>(k));vector<int>x,y;
 for(long n=0;n<N;n++){long m=n;int s=0;for(auto&r:M)for(int&e:r){e=m%p;m/=p;s+=e;}
  bool R=1,C=1;for(int i=0;i<k;i++){int u=1,w=1;for(int j=0;j<k;j++){u+=M[i][j];w+=M[j][i];}R&=u%p==0;C&=w%p==0;}
  bool all=1,od=0,sw=1;
  for(auto&q:P){Mat A=M;for(int i=0;i<k;i++)A[i][q[i]]=(A[i][q[i]]+1)%p;int r=rk(A,x);if(r==k){all=0;break;}
   if(r==k-1){od=1;Mat B=A;for(int i=0;i<k;i++)for(int j=0;j<k;j++)B[i][j]=A[j][i];rk(B,y);vector<int>qi(k);for(int i=0;i<k;i++)qi[q[i]]=i;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(x[i]!=x[j]&&y[qi[i]]!=y[qi[j]])sw=0;}}
  hyp+=all;dich+=R||C;if(all!=(R||C)||(all&&(!od||!sw||(s+k)%p)))bad++;}
 printf("p=%d k=%d total=%ld hyp=%ld dichotomy=%ld violations=%ld\n",p,k,N,hyp,dich,bad);}
