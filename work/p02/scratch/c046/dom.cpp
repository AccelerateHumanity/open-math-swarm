// read graph6 from stdin; compute domination polynomial; filter by Newton inequalities; check sunlike structure
#include <bits/stdc++.h>
using namespace std;
int main(){
  string s; long long cnt=0,newton=0;
  while(getline(cin,s)){
    int n=s[0]-63; vector<unsigned> adj(n,0);
    int bit=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=1+bit/6, off=5-bit%6; if((s[byte]-63)>>off&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} bit++;}
    vector<unsigned> cl(n); for(int i=0;i<n;i++)cl[i]=adj[i]|(1u<<i);
    vector<long long> a(n+1,0); unsigned full=(1u<<n)-1;
    for(unsigned S=1;S<=full;S++){unsigned cov=0; for(unsigned T=S;T;T&=T-1)cov|=cl[__builtin_ctz(T)]; if(cov==full)a[__builtin_popcount(S)]++;}
    cnt++;
    // poly = x^g * q(x), coefficients a[g..n]
    int g=0; while(a[g]==0)g++;
    int m=n-g; bool ok=true;
    // Newton for q of degree m: coefficients b_k=a[g+k]
    for(int k=1;k<m;k++){ long double L=(long double)a[g+k]*a[g+k], R=(long double)a[g+k-1]*a[g+k+1]*(1.0L+1.0L/k)*(1.0L+1.0L/(m-k)); if(L<R*(1-1e-15L)){ok=false;break;}}
    if(!ok)continue;
    newton++;
    // sunlike check (connected graph, n>=2)
    bool sun=true;
    if(n==2) sun=true; else {
      vector<int> leafcnt(n,0); vector<bool> leaf(n,false);
      for(int i=0;i<n;i++) if(__builtin_popcount(adj[i])==1){leaf[i]=true; leafcnt[__builtin_ctz(adj[i])]++;}
      for(int i=0;i<n;i++) if(!leaf[i] && (leafcnt[i]<1||leafcnt[i]>2)) sun=false;
    }
    if(!sun){ printf("%s",s.c_str()); for(int k=g;k<=n;k++)printf(" %lld",a[k]); printf("\n"); }
  }
  fprintf(stderr,"graphs %lld newton-pass %lld\n",cnt,newton);
}
