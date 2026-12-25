// TabuCol for KG(2n,n,r): ./tabu n r k iters seed
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**v){int n=atoi(v[1]),r=atoi(v[2]),k=atoi(v[3]);long it=atol(v[4]);int seed=atoi(v[5]);mt19937 g(seed);
 vector<u>S;for(u m=0;m<(1u<<2*n);m++)if(__builtin_popcount(m)==n)S.push_back(m);int V=S.size();
 vector<vector<int>>N(V);for(int i=0;i<V;i++)for(int j=0;j<V;j++)if(i!=j&&__builtin_popcount(S[i]&S[j])<r)N[i].push_back(j);
 int glob=1e9;for(int rs=0;;rs++){ if(rs>=(c>6?atoi(v[6]):5))break;
 vector<int>C(V);for(auto&x:C)x=g()%k;vector<int>G(V*k,0);vector<long>T(V*k,0);
 for(int i=0;i<V;i++)for(int j:N[i])G[i*k+C[j]]++;
 long f=0;for(int i=0;i<V;i++)f+=G[i*k+C[i]];f/=2;long best=f;
 for(long t=1;t<=it&&f;t++){int bd=1e9,cnt=0,bi=0,bc=0,nc=0;
  for(int i=0;i<V;i++)if(G[i*k+C[i]]){nc++;int o=G[i*k+C[i]];for(int q=0;q<k;q++)if(q!=C[i]){int d=G[i*k+q]-o;if(T[i*k+q]>t&&f+d>=best)continue;if(d<bd){bd=d;cnt=1;bi=i;bc=q;}else if(d==bd&&g()%++cnt==0){bi=i;bc=q;}}}
  if(bd==1e9)continue;int o=C[bi];C[bi]=bc;f+=bd;T[bi*k+o]=t+g()%10+(long)(0.6*nc);for(int j:N[bi]){G[j*k+o]--;G[j*k+bc]++;}
  if(f<best)best=f;}
 printf("n=%d k=%d run %d best %ld\n",n,k,rs,best);fflush(stdout);
 if(!f){string fn="col_"+to_string(n)+"_"+to_string(k)+".txt";ofstream o(fn);for(int i=0;i<V;i++)o<<S[i]<<" "<<C[i]<<"\n";printf("FOUND %s\n",fn.c_str());return 0;}}
}
