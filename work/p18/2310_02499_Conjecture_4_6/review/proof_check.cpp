// Independent exhaustive check (reviewer, part PROOF) for S={132,312}. Labels 0..n-1, parent -1 = root.
// Avoidance is tested straight from the definition (all increasing-depth triples/pairs), not through "nice".
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
static bool chains(const V&p, vector<V>&A){int n=p.size();A.assign(n,{});for(int v=0;v<n;v++){int u=p[v],c=0;while(u>=0){if(u==v||++c>n)return false;A[v].push_back(u);u=p[u];}reverse(A[v].begin(),A[v].end());}return true;}
static int good(const V&p,const vector<V>&A){int n=p.size(),g=0;vector<char>s(n,0);for(int x:p)if(x>=0)s[x]=1;for(int w=0;w<n;w++)if(!s[w]){bool ok=true;for(int a:A[w])ok&=a<w;if(ok)g|=1<<w;}return g;}
static void flags(const vector<V>&A,bool&c132,bool&c312,bool&c21,bool&c12,bool&nice){int n=A.size();c132=c312=c21=c12=false;nice=true;for(int v=0;v<n;v++){auto&a=A[v];int k=a.size();for(int i=0;i<k;i++){(a[i]>v?c21:c12)=true;for(int j=i+1;j<k;j++){if(a[i]<v&&v<a[j])c132=true;if(a[j]<v&&v<a[i])c312=true;}for(int j=0;j<k;j++)if(a[i]<v&&v<a[j])nice=false;}}}
int main(int c,char**v){int NM=atoi(v[1]);vector<vector<long long>>N(NM+2,vector<long long>(NM+3,0));long long fac=1;
for(int n=1;n<=NM;n++){fac*=n;V p(n,-1);long long tot=0,f=0,f1=0,f2=0;vector<long long>cnt(n+1,0),lf(n,0),inc(n,0);bool eq=true;unordered_set<long long>seen;long long ins=0;bool insok=true;
 vector<V>A,B;
 while(true){if(chains(p,A)){tot++;bool a,b,d,e,nc;flags(A,a,b,d,e,nc);if(nc!=(!a&&!b))eq=false;if(!d&&!b)f1++;if(!a&&!e)f2++;
   int g=good(p,A);
   if(!d){for(int w=0;w<n;w++)if(g>>w&1)lf[w]++;}
   if(!a&&!b){f++;int k=__builtin_popcount(g);cnt[k]++;
    if(n<NM)for(int t=-1;t<2*n;t++){V q(n+1);for(int i=0;i<n;i++)q[i+1]=p[i]<0?-1:p[i]+1;if(t<n)q[0]=t<0?-1:t+1;else{int w=t-n;if(!(g>>w&1))continue;q[0]=q[w+1];q[w+1]=0;}
      ins++;bool x,y,z,u,m;if(!chains(q,B)){insok=false;continue;}flags(B,x,y,z,u,m);if(x||y)insok=false;int h=__builtin_popcount(good(q,B));if(h<k-(t>=0&&t<n))insok=false;long long code=0;for(int s:q)code=code*(n+3)+s+1;if(!seen.insert(code).second)insok=false;}}}
  int i=0;while(i<n&&++p[i]==n)p[i++]=-1;if(i==n)break;}
 for(int a=n;a>=0;a--)N[n][a]=cnt[a]+N[n][a+1];
 long long tt=1;for(int i=0;i<n-1;i++)tt*=n+1;
 bool leaf=true,base=true,step=true;for(int j=0;j<n;j++)leaf&=lf[j]*n==fac*(j+1);
 for(int a=0;4*a<=n;a++)base&=4*N[n][a]>=fac;
 if(n>1)for(int a=1;a<n;a++)step&=N[n][a-1]>=(long long)(n+a)*N[n-1][a];
 printf("n=%d forests=%lld(%d) f(S)=%lld f(21,312)=%lld f(132,12)=%lld n!=%lld nice<=>avoid:%d leafcount:%d base:%d step:%d insertions=%lld ok:%d\n",n,tot,tot==tt,f,f1,f2,fac,eq,leaf,base,step,ins,insok);fflush(stdout);
 double c=pow(1.1,1/9.0);assert(f>=pow(c,n)*fac/8);}
}
