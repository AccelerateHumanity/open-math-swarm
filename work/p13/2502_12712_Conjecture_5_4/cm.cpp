// count model search. usage: cm seed s maxgen M trials cap
#include <bits/stdc++.h>
using namespace std;
int s,T,m; vector<vector<int>> ty; vector<int> Smask;
vector<vector<int>> P; vector<int> cur; int cap; bool over;
void rec(int i,int left,vector<int>&rem,int cov){
  if(over) return;
  if(i==m){ if(left) return; for(int j=0;j<s;j++) if(rem[j]>0 && !(cov>>j&1)) return; P.push_back(cur); if((int)P.size()>cap) over=true; return;}
  int mx=left; for(int j=0;j<s;j++) if(ty[i][j]>0) mx=min(mx,rem[j]/ty[i][j]);
  for(int c=0;c<=mx;c++){ cur[i]=c; for(int j=0;j<s;j++) rem[j]-=c*ty[i][j];
    rec(i+1,left-c,rem,c>0?(cov|Smask[i]):cov); for(int j=0;j<s;j++) rem[j]+=c*ty[i][j]; }
  cur[i]=0;
}
int bott(){ int n=P.size(); if(n<=1) return 0; vector<int> d(n,INT_MAX); vector<char> in(n,0); d[0]=0; int best=0;
  for(int it=0;it<n;it++){ int u=-1; for(int v=0;v<n;v++) if(!in[v]&&(u<0||d[v]<d[u])) u=v; in[u]=1; best=max(best,d[u]);
    for(int v=0;v<n;v++) if(!in[v]){ int x=0; for(int t=0;t<m;t++) x+=abs(P[u][t]-P[v][t]); x/=2; if(x<d[v]) d[v]=x; } }
  return best; }
int main(int argc,char**argv){ int seed=atoi(argv[1]); s=atoi(argv[2]); int mg=atoi(argv[3]); int M=atoi(argv[4]); int trials=atoi(argv[5]); cap=atoi(argv[6]);
  mt19937 rng(seed);
  for(int tr=0;tr<trials;tr++){
    int ng=1+rng()%4; vector<vector<int>> g;
    for(int q=0;q<ng;q++){ vector<int> v(s); int sm=0; for(auto&x:v){x=rng()%(mg+1); sm+=x;} if(sm) g.push_back(v);} if(g.empty()) continue;
    T=0; for(auto&a:g)for(auto&b:g)for(int j=0;j<s;j++) T=max(T,a[j]+b[j]);
    auto inI=[&](vector<int>&x){ for(auto&a:g){bool ok=1; for(int j=0;j<s;j++) if(x[j]<a[j]) ok=0; if(ok) return true;} return false;};
    auto inII=[&](vector<int>&x){ for(auto&a:g)for(auto&b:g){bool ok=1; for(int j=0;j<s;j++) if(x[j]<a[j]+b[j]) ok=0; if(ok) return true;} return false;};
    ty.clear(); Smask.clear(); vector<int> x(s,0);
    while(true){ if(inI(x)&&!inII(x)){ ty.push_back(x); int mk=0; for(int j=0;j<s;j++) if(x[j]==T) mk|=1<<j; Smask.push_back(mk);} int j=0; while(j<s&&x[j]==T){x[j]=0;j++;} if(j==s) break; x[j]++; }
    m=ty.size(); cur.assign(m,0);
    int best=0; vector<int> barg; int bk=0;
    vector<int> a(s,0);
    while(true){ int sm=0; for(int v:a) sm+=v;
      for(int k=2;k<=sm;k++){ P.clear(); over=false; vector<int> rem=a; rec(0,k,rem,0); if(over||P.empty()) continue; int b=bott(); if(b>best){best=b;barg=a;bk=k;} }
      int j=0; while(j<s&&a[j]==M){a[j]=0;j++;} if(j==s) break; a[j]++; }
    if(best>=3){ printf("gens:"); for(auto&v:g){printf(" (");for(int t:v)printf("%d,",t);printf(")");} printf(" T=%d types=%d best=%d at (",T,m,best); for(int t:barg)printf("%d,",t); printf(") k=%d\n",bk); fflush(stdout);}
  }
  puts("end");
}
