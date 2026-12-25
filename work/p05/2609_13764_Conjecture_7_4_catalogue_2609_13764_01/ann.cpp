// annealing of cover potentials for random pi: are the best rho found avoiding?
#include <bits/stdc++.h>
using namespace std;int n,m;
int occ(const int*s){int t=0;for(int i=0;i<n;i++){int b=s[i],L=-1,Lp=-1,H=1e9,Hp=-1;for(int l=i+1;l<n;l++){int c=s[l];if(c>b){if(c<H){if(L>=0&&Hp>=0&&Lp<Hp)t++;H=c;Hp=l;}}else if(c>L){L=c;Lp=l;}}}return t;}
double pot(const int*s,int q){double P=0;for(int i=0;i<n;i++){int mn=1e9;for(int j=i+1;j<n;j++)if(s[j]>s[i]&&s[j]<mn){mn=s[j];int x=j-i,y=s[j]-s[i];P+=q==0?1:q==1?min(x,y):q==2?(double)x*y:q==3?x+y:log(x*y)+1;}}return P;}
int main(int a,char**v){m=atoi(v[1]);n=2*m-1;int T=atoi(v[2]);const char*nm[]={"n12","min","area","len","logarea"};
 for(int q=0;q<5;q++){int good=0;double so=0;for(int t=0;t<T;t++){mt19937 g(t+1);vector<int>p(m),r(m-1);iota(p.begin(),p.end(),1);iota(r.begin(),r.end(),1);shuffle(p.begin(),p.end(),g);double B=1e18;int Bo=-1;
   for(int rs=0;rs<4;rs++){shuffle(r.begin(),r.end(),g);int s[200];for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*r[i];}double c=pot(s,q);double T0=c/n*1.5,T1=T0/300;int IT=60000;for(int it=0;it<IT;it++){double Te=T0*pow(T1/T0,(double)it/IT);int i=g()%(m-1),j=g()%(m-1);if(i==j)continue;swap(s[2*i+1],s[2*j+1]);double d=pot(s,q);if(d<=c||exp((c-d)/Te)*4294967296.0>g())c=d;else swap(s[2*i+1],s[2*j+1]);if(c<B-1e-9){B=c;Bo=occ(s);}}}
   good+=Bo==0;so+=Bo;}
  printf("m=%d %s: best-found avoids %d/%d, mean occ %.2f\n",m,nm[q],good,T,so/T);fflush(stdout);}}
