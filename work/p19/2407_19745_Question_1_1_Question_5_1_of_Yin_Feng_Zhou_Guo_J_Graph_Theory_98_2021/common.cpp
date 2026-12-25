// For x=id on [k], each orbit type of y, count z with d(x,z)=d(y,z)=r. usage: common n k
// types: y as partial map i->y_i on [n]; components: cycles and paths. invariant: sorted cycles(len), paths starting in [k]
#include <bits/stdc++.h>
using namespace std;int n,k;typedef vector<int> V;
string type(const V&y){vector<int>c;vector<int>p;vector<char>in(n,0);for(int i=0;i<k;i++)in[y[i]]=1;vector<char>s(n,0);
 for(int i=0;i<k;i++)if(!in[i]){int j=i,l=0;while(j<k){s[j]=1;j=y[j];l++;}p.push_back(l);}
 for(int i=0;i<k;i++)if(!s[i]){int j=i,l=0;while(!s[j]){s[j]=1;j=y[j];l++;}if(l>1)c.push_back(l);}
 sort(c.begin(),c.end());sort(p.begin(),p.end());string r="c";for(int a:c)r+=char('0'+a);r+="p";for(int a:p)r+=char('0'+a);return r;}
map<string,V> reps;vector<V> all;V cur;vector<char>u;
void rec(){if((int)cur.size()==k){all.push_back(cur);return;}for(int v=0;v<n;v++)if(!u[v]){u[v]=1;cur.push_back(v);rec();cur.pop_back();u[v]=0;}}
int main(int c,char**a){n=atoi(a[1]);k=atoi(a[2]);u.assign(n,0);rec();for(auto&y:all)reps.emplace(type(y),y);
 map<int,vector<tuple<long,int,string>>> R;
 for(auto&[t,y]:reps){int d=0;for(int i=0;i<k;i++)d+=y[i]!=i;if(!d)continue;vector<long>m(k+1,0);
  for(auto&z:all){int p=0,q=0;for(int i=0;i<k;i++){p+=z[i]!=i;q+=z[i]!=y[i];}if(p==q)m[p]++;}
  for(int r=1;r<=k;r++)R[r].push_back({m[r],d,t});}
 int dm=k==n?2:1;
 for(int r=2;r<=k;r++){auto&v=R[r];sort(v.rbegin(),v.rend());auto[m0,d0,t0]=v[0];auto[m1,d1,t1]=v[1];bool ok=d0==dm&&m1<m0;
  printf("n%d k%d r%d %s  1st %ld d%d %s  2nd %ld d%d %s",n,k,r,ok?"OK ":"BAD",m0,d0,t0.c_str(),m1,d1,t1.c_str());
  if(!ok)for(auto&[m,d,t]:v)if(d==dm)printf("  [min-dist value %ld, mult %ld]",m,(long)count_if(v.begin(),v.end(),[&](auto&w){return get<0>(w)==m;}));puts("");}}
