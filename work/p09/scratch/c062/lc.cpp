// 2608.30002 Conj 9.3: min of q_i^2/(q_{i-1}q_{i+1}) for Q_k(x), long double DP
#include <bits/stdc++.h>
using namespace std; typedef long double L;
int main(int c_,char**v){int K=atoi(v[1]),st=atoi(v[2]);
for(int k=st;k<=K;k+=st){int D=2*k+2; int n=k+1;
 // dims a,b,c,last(3),flag(2),poly ; roll over a
 auto id=[&](int b,int c,int l,int f){return ((b*n+c)*3+l)*2+f;};
 vector<vector<L>> cur(n*n*6,vector<L>(D,0)),nx; vector<L> res(D,0);
 // process within a: transitions 2,3 increase b,c; transition 1 increases a
 cur[id(0,0,0,0)][0]=1;
 for(int a=1;a<=k;a++){ if(a>1)nothing:; 
  if(a==1){} 
  nx.assign(n*n*6,vector<L>(D,0));
  for(int b=0;b<=a;b++)for(int c=0;c<=b;c++)for(int l=0;l<3;l++)for(int f=0;f<2;f++){auto&P=cur[id(b,c,l,f)];
    bool nz=false;for(L x:P)if(x!=0){nz=true;break;} if(!nz)continue;
    if(b<a){int g=(f||c>0); if(!(g&&a<k)){auto&R=cur[id(b+1,c,1,g)];int s=l>1;for(int i=0;i+s<D;i++)R[i+s]+=P[i];}}
    if(c<b){auto&R=cur[id(b,c+1,2,f)];for(int i=0;i<D;i++)R[i]+=P[i];}
    if(a<k&&!f){auto&R=nx[id(b,c,0,0)];int s=l>0;for(int i=0;i+s<D;i++)R[i+s]+=P[i];}
    if(a==k&&b==k&&c==k)for(int i=0;i<D;i++)res[i]+=P[i];}
  cur.swap(nx);}
 L tot=0,mn=1e9;int at=0,d=0;for(int i=0;i<D;i++){tot+=res[i];if(res[i]>0)d=i;}
 for(int i=1;i<d;i++){L r=res[i]*res[i]/(res[i-1]*res[i+1]);if(r<mn)mn=r,at=i;}
 printf("k %d total %.6Lg deg %d minratio %.6Lf at %d; top %Lg %Lg %Lg %Lg\n",k,tot,d,mn,at,res[d],res[d-1],res[d-2],res[d-3]);fflush(stdout);}
}
