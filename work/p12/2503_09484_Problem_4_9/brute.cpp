// All 2^22 edge subsets of the 23-vertex tree: b_nu for every type nu, then Theorem 4.1 of arXiv:2503.09484.
#include <bits/stdc++.h>
using namespace std;
int main(){ // vertices 1..20 spine, 21 leaf at 11, 22 23 leaves at 12
 vector<pair<int,int>> E; for(int i=1;i<20;i++)E.push_back({i,i+1}); E.push_back({11,21});E.push_back({12,22});E.push_back({12,23});
 map<vector<int>,long long> b;
 // cut[i]=1: edge i removed. Process bottom-up: parent[v]<v in label order for all v>1.
 int par[24]={0}; for(int i=2;i<=20;i++)par[i]=i-1; par[21]=11;par[22]=par[23]=12;
 int ord[23]={23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1};
 for(unsigned m=0;m<(1u<<22);m++){ int s[24]; for(int i=1;i<24;i++)s[i]=1; vector<int> t;
  for(int k=0;k<22;k++){int v=ord[k]; if(m>>(v-2)&1)t.push_back(s[v]); else s[par[v]]+=s[v];}
  t.push_back(s[1]); sort(t.rbegin(),t.rend()); b[t]++; }
 printf("types with a connected partition: %zu of 1255 partitions of 23\n",b.size());
 long long c=0; for(auto&[t,x]:b){int odd=0,o=0; for(int p:t) if(p&1){odd++;o=p;} if(odd!=1||o<3)continue; int l=t.size()-1; long long w=x*o; w<<=l; int k=10; c+=((k-l)&1)?-w:w;}
 printf("[e_(3,2^10)] X_T = %lld\n",c);
 // other coefficients [e_(s,t^k)], gcd(s,t)=1, by the same theorem: print the negative ones
 for(int t=2;t<23;t++)for(int s=2;s+t<=23;s++){ if((23-s)%t||__gcd(s,t)!=1)continue; int k=(23-s)/t; long long c=0;
  for(auto&[v,x]:b){int non=0,o=0;for(int p:v)if(p%t){non++;o=p;} if(non!=1||o<s||(o-s)%t)continue; int l=v.size()-1; long long w=x*o;for(int i=0;i<l;i++)w*=t; c+=((k-l)&1)?-w:w;}
  if(c<0)printf("negative: [e_(%d,%d^%d)] X_T = %lld\n",s,t,k,c);}
}
