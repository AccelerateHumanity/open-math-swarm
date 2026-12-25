// for every pi: do the minimisers of #Box(12) (over rho) avoid Box(2143)? With tie-breakers; also 2-swap local minima
#include <bits/stdc++.h>
using namespace std;
int n;
bool avoids(const int*s){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
int box12(const int*s){int t=0;for(int i=0;i<n;i++){int m=1e9;for(int j=i+1;j<n;j++)if(s[i]<s[j]&&s[j]<m){t++;m=s[j];}}return t;}
int box21(const int*s){int t=0;for(int i=0;i<n;i++){int m=-1;for(int j=i+1;j<n;j++)if(s[i]>s[j]&&s[j]>m){t++;m=s[j];}}return t;}
int inv(const int*s){int t=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)t+=s[i]>s[j];return t;}
int main(int a,char**v){int m=atoi(v[1]);n=2*m-1;vector<int>p(m);iota(p.begin(),p.end(),1);
 long N=0,all=0,some=0,invmaxall=0,invminall=0,b21maxall=0,b21minall=0,localbad=0,lb=0;int shown=0;
 do{N++;vector<int>r(m-1);iota(r.begin(),r.end(),1);
  struct R{int b,i,c;bool ok;vector<int>r;};vector<R>best;int bb=1e9;map<vector<int>,pair<int,bool>>M;
  do{int s[40];for(int i=0;i<m;i++){s[2*i]=2*p[i]-1;if(i<m-1)s[2*i+1]=2*r[i];}int b=box12(s);bool o=avoids(s);if(m<=6)M[r]={b,o};
   if(b<bb){bb=b;best.clear();}if(b==bb)best.push_back({b,inv(s),box21(s),o,r});}while(next_permutation(r.begin(),r.end()));
  bool A=true,S=false;for(auto&x:best){A&=x.ok;S|=x.ok;}all+=A;some+=S;
  auto t=[&](auto f){int mx=-1e9;for(auto&x:best)mx=max(mx,f(x));for(auto&x:best)if(f(x)==mx&&!x.ok)return 0;return 1;};
  invmaxall+=t([](R&x){return x.i;});invminall+=t([](R&x){return -x.i;});b21maxall+=t([](R&x){return x.c;});b21minall+=t([](R&x){return -x.c;});
  if(!A&&shown<6){shown++;for(int x:p)printf("%d ",x);puts("");for(auto&x:best){printf("   b=%d inv=%d b21=%d ok=%d :",x.b,x.i,x.c,x.ok);for(int y:x.r)printf(" %d",y);puts("");}}
  if(m<=6){bool any=false;for(auto&kv:M)if(!kv.second.second){auto q=kv.first;bool imp=false;for(int i=0;i<m-1&&!imp;i++)for(int j=i+1;j<m-1;j++){swap(q[i],q[j]);if(M[q].first<kv.second.first)imp=true;swap(q[i],q[j]);if(imp)break;}if(!imp){localbad++;any=true;}}lb+=any;}
 }while(next_permutation(p.begin(),p.end()));
 printf("m=%d N=%ld all=%ld some=%ld | tie invmax %ld invmin %ld b21max %ld b21min %ld | nonavoiding strict-local minima %ld (pi %ld)\n",m,N,all,some,invmaxall,invminall,b21maxall,b21minall,localbad,lb);}
