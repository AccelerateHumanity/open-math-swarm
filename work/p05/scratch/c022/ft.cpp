// r=3 cross-intersecting, unequal biases <=2/3: exhaustive n<=4 over (F1,F2), optimal F3
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;
int main(){vector<U> cur={0,1};int len=1;for(int n=1;n<=4;n++){vector<U>nx;for(U a:cur)for(U b:cur)if(!(a&~b))nx.push_back(a|b<<len);len*=2;cur=nx;int N=1<<n;
 vector<U> hit(N,0);for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a&b)hit[a]|=1u<<b;
 vector<array<double,3>> P;double g[]={.02,.1,.2,.3,.4,.5,.55,.6,.64,2./3};for(double a:g)for(double b:g)for(double c:g)if(a<=b)P.push_back({a,b,c});
 // F3 table: for pair, meets set
 set<array<U,3>> T;for(U a:cur)for(U b:cur){if(!a||!b)continue;U m=0;for(int i=0;i<N;i++)if(a>>i&1)for(int j=0;j<N;j++)if(b>>j&1)m|=1u<<(i&j);U f=(N==32)?~0u:((1u<<N)-1);for(int i=0;i<N;i++)if(m>>i&1)f&=hit[i];if(f)T.insert({a,b,f});}
 double w=0;array<double,3>wp{};array<U,3>wt{};long nonstar=0;for(auto&p:P){vector<unordered_map<U,double>>mu(3);auto M=[&](int k,U f){auto it=mu[k].find(f);if(it!=mu[k].end())return it->second;double s=0;for(int i=0;i<N;i++)if(f>>i&1)s+=pow(p[k],__builtin_popcount(i))*pow(1-p[k],n-__builtin_popcount(i));return mu[k][f]=s;};
  for(auto&t:T){double r=M(0,t[0])*M(1,t[1])*M(2,t[2])/(p[0]*p[1]*p[2]);if(r>w+1e-12){w=r;wp=p;wt=t;}if(r>1+1e-9)nonstar++;}}
 printf("n=%d triples=%zu max ratio=%.12f at p=%g %g %g F=%x %x %x viol=%ld\n",n,T.size(),w,wp[0],wp[1],wp[2],wt[0],wt[1],wt[2],nonstar);fflush(stdout);}
}
