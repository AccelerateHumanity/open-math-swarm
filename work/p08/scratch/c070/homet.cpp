#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; int bad=0;
void test(const P&lam){int k=lam.size(); vector<P> A; P p(k); function<void(int)> g=[&](int i){if(i==k){A.push_back(p);return;}int m=i?min(lam[i],p[i-1]):lam[i];for(int x=0;x<=m;x++){p[i]=x;g(i+1);}};g(0);
 map<P,int> id;for(size_t i=0;i<A.size();i++)id[A[i]]=i; vector<char>s(A.size());map<int,pair<int,P>>f;
 for(size_t i=0;i<A.size();i++)if(!s[i]){int j=i,c=0,t=0;while(!s[j]){s[j]=1;c++;P&q=A[j];P r(k);for(int x=0;x<k;x++){if(q[x]>(x+1<k?q[x+1]:0))t++;if(q[x]<lam[x]&&(!x||q[x-1]>q[x]))for(int y=0;y<=x;y++)r[y]=max(r[y],q[x]+1);}j=id[r];}
  auto it=f.find(c);if(it==f.end())f[c]={t,A[i]};else if(it->second.first!=t){bad++;if(bad<40){printf("BAD");for(int x:lam)printf(" %d",x);printf(" size %d sums %d %d\n",c,t,it->second.first);fflush(stdout);}return;}}}
int main(int a,char**v){for(int n=2;n<=atoi(v[1]);n++){long c=0;P p;function<void(int,int)>g=[&](int r,int m){if(!r){if((int)p.size()<=p[0]){test(p);c++;}return;}for(int x=min(r,m);x;x--){p.push_back(x);g(r-x,x);p.pop_back();}};g(n,n);printf("n=%d shapes=%ld bad=%d\n",n,c,bad);fflush(stdout);}}
