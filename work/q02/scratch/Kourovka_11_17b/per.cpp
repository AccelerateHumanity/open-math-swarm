#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; typedef unsigned __int128 u128; typedef unsigned long long ull;
mt19937_64 R(12345); int n;
P mul(const P&a,const P&b){P c(n);for(int i=0;i<n;i++)c[i]=b[a[i]];return c;}
P inv(const P&a){P c(n);for(int i=0;i<n;i++)c[a[i]]=i;return c;}
map<ull,int> fac(ull x){map<ull,int>m;for(ull p=2;p*p<=x;p++)while(x%p==0){m[p]++;x/=p;}if(x>1)m[x]++;return m;}
int main(int c,char**v){ifstream f(v[1]);int k;f>>n>>k;double T=atof(v[2]);vector<P>s(k,P(n));for(auto&g:s)for(int&x:g)f>>x;
 while(s.size()<12)s.push_back(s[R()%k]); P acc=s[0];
 auto rnd=[&]{int i=R()%s.size(),j;do j=R()%s.size();while(i==j);P g=R()&1?s[j]:inv(s[j]);s[i]=R()&1?mul(s[i],g):mul(g,s[i]);acc=mul(acc,s[i]);return acc;};
 for(int i=0;i<500;i++)rnd();
 map<ull,int>E,D;map<ull,ull>wit;
 auto ordr=[&](const P&a){ull l=1;vector<char>z(n);for(int i=0;i<n;i++)if(!z[i]){ull t=0;for(int j=i;!z[j];j=a[j])z[j]=1,t++;l=lcm(l,t);}return l;};
 for(int i=0;i<20000;i++){auto m=fac(ordr(rnd()));for(auto&q:m)E[q.first]=max(E[q.first],q.second);}
 auto t0=chrono::steady_clock::now();long tr=0,un=0;auto ok=[&]{for(auto&q:E)if(D[q.first]<q.second)return false;return true;};
 while(!ok()){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>T)break;
  P y=rnd(),x=rnd(),t(n),xi(n),yi=inv(y);
  auto step=[&](P&a){for(int i=0;i<n;i++)xi[a[i]]=i;for(int i=0;i<n;i++)t[i]=y[a[yi[xi[i]]]];a.swap(t);};
  ull pw=1,lam=0;P sv=x;bool done=false;for(ull it=0;it<200000000ull/n;it++){step(x);lam++;if(x==sv){done=true;break;}if(lam==pw){sv=x;pw*=2;lam=0;}}
  tr++;if(!done){un++;continue;}
  for(auto&q:fac(lam))if(q.second>D[q.first]){D[q.first]=q.second;}}
 ull e=1;for(auto&q:E)for(int i=0;i<q.second;i++)e*=q.first;
 printf("%-7s deg %d exp %llu %s trials %ld unfinished %ld",v[1]+2,n,e,ok()?"DIVIDES":"NOT-YET",tr,un);
 for(auto&q:E)if(D[q.first]<q.second)printf(" missing %llu^%d(have %d)",q.first,q.second,D[q.first]);puts("");}
