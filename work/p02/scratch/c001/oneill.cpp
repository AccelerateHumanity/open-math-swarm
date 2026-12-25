// min # nonorthogonal pairs in N-subsets of V (odd: F_2^{2k} symplectic; even: F_2^{2k-1}, radical dim 1)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**v){int k=atoi(v[1]);int even=atoi(v[2]);double T=atof(v[3]);
 int m=even?k-1:k; int n=1<<(2*m+(even?1:0)); u mask=(1u<<m)-1;
 vector<vector<char>>B(n,vector<char>(n));
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){u x=a&((1u<<2*m)-1),y=b&((1u<<2*m)-1);
  B[a][b]=(__builtin_popcount((x&mask)&(y>>m))+__builtin_popcount((y&mask)&(x>>m)))&1;}
 mt19937 r(7); int K=1<<k;
 for(int s=1;s<=K;s++){int N=K+s;long tgt=(long)s*K/2;long best=1e18;auto t0=clock();int hits=0;
  while((clock()-t0)<T*CLOCKS_PER_SEC&&best>=tgt){
   vector<int>p(n);iota(p.begin(),p.end(),0);
   shuffle(p.begin(),p.end(),r);
   if(r()%2){ // start with structure: random partial by sorting by orthogonality w/ random vecs
     vector<int>a(m); for(auto&x:a)x=r()%n; vector<int>sc(n); for(int x=0;x<n;x++){for(int y:a)sc[x]+=B[x][y];}
     stable_sort(p.begin(),p.end(),[&](int x,int y){return sc[x]<sc[y];});}
   vector<char>in(n);vector<int>d(n),tb(n);for(int i=0;i<N;i++)in[p[i]]=1;
   for(int x=0;x<n;x++)for(int i=0;i<N;i++)d[x]+=B[x][p[i]];
   long e=0;for(int i=0;i<N;i++)e+=d[p[i]];e/=2; long lb=e;
   int stall=0;
   for(int it=1;stall<600;it++){
     int bx=-1,by=-1,bd=-1e9,cn=0;for(int x=0;x<n;x++)if(in[x]&&tb[x]<it){if(d[x]>bd)bd=d[x],bx=x,cn=1;else if(d[x]==bd&&r()%++cn==0)bx=x;}
     if(bx<0)break; int m2=1e9;cn=0;for(int y=0;y<n;y++)if(!in[y]&&tb[y]<it){int q=d[y]-B[y][bx];if(q<m2)m2=q,by=y,cn=1;else if(q==m2&&r()%++cn==0)by=y;}
     if(by<0)break; in[bx]=0;in[by]=1;e+=m2-bd;tb[bx]=it+3+r()%8;tb[by]=it+3+r()%8;
     for(int x=0;x<n;x++)d[x]+=B[x][by]-B[x][bx];
     if(e<lb)lb=e,stall=0;else stall++;
     if(lb<tgt)break;}
   if(lb<best)best=lb,hits=1;else if(lb==best)hits++;
  }
  printf("k=%d n=%d s=%d best=%ld target=%ld hits=%d %s\n",k,2*k+1-even,s,best,tgt,hits,best<tgt?"<<<<COUNTER":"");fflush(stdout);}
}
