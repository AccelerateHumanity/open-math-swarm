// swap descent for weighted cover potentials at larger m: how often is a swap-local minimum non-avoiding?
#include <bits/stdc++.h>
using namespace std;int n,m;
int occ(const int*s){int t=0;for(int i=0;i<n;i++){int b=s[i],L=-1,Lp=-1,H=1e9,Hp=-1;for(int l=i+1;l<n;l++){int c=s[l];if(c>b){if(c<H){if(L>=0&&Hp>=0&&Lp<Hp)t++;H=c;Hp=l;}}else if(c>L){L=c;Lp=l;}}}return t;}
double tb[200][200],w[3];
double pot(const int*s){double P=0;for(int i=0;i<n;i++){int mn=1e9;for(int j=i+1;j<n;j++)if(s[j]>s[i]&&s[j]<mn){mn=s[j];P+=w[!(s[i]&1)+!(mn&1)]*tb[j-i][mn-s[i]];}}return P;}
int main(int a,char**v){m=atoi(v[1]);n=2*m-1;int T=atoi(v[2]);
 const char*nm[]={"area","sqrt area","len","min","harm"};
 for(int q=0;q<5;q++)for(double r:{1.0,2.0,2.5,3.0,5.0}){w[0]=r*r;w[1]=r;w[2]=1;for(int x=1;x<n;x++)for(int y=1;y<n;y++)tb[x][y]=q==0?x*y:q==1?sqrt(x*y):q==2?x+y:q==3?min(x,y):1.0*x*y/(x+y);
  int bad=0;long so=0;mt19937 g(7);for(int t=0;t<T;t++){vector<int>p(m),z(m-1);iota(p.begin(),p.end(),1);iota(z.begin(),z.end(),1);shuffle(p.begin(),p.end(),g);shuffle(z.begin(),z.end(),g);int s[200];for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*z[i];}
   double c=pot(s);while(1){double b=c-1e-9;int bi=-1,bj=-1;for(int i=1;i<n;i+=2)for(int j=i+2;j<n;j+=2){swap(s[i],s[j]);double d=pot(s);swap(s[i],s[j]);if(d<b){b=d;bi=i;bj=j;}}if(bi<0)break;swap(s[bi],s[bj]);c=b;}
   int o=occ(s);bad+=o>0;so+=o;}
  printf("m=%d %-9s r=%.1f nonavoiding local minima %d/%d mean occ %.2f\n",m,nm[q],r,bad,T,(double)so/T);fflush(stdout);}}
