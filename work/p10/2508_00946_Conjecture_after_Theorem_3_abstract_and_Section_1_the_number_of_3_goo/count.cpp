// count 3-good partitions of [n], largest free element first; stops at CAP if given
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n; vector<char> f; ll cnt,cap,nodes,nodecap; bool pr; vector<vector<int>> st;
bool stop(){return (cap&&cnt>=cap)||(nodecap&&nodes>=nodecap);}
void rec(int m){ while(m>0&&!f[m])m--; nodes++;
 if(m==0){cnt++; if(pr){for(auto&v:st){printf("{");for(size_t i=0;i<v.size();i++)printf(i?",%d":"%d",v[i]);printf("} ");}puts("");}return;}
 f[m]=0;
 for(ll s=1;s<=3LL*m;s*=3){ if(s<m)continue; ll r=s-m;
  if(r==0){st.push_back({m});rec(m-1);st.pop_back();}
  else{ if(r<m&&f[r]){f[r]=0;st.push_back({m,(int)r});rec(m-1);st.pop_back();f[r]=1;}
   for(ll y=min<ll>(m-1,r-1);2*y>r;y--){ll z=r-y; if(f[y]&&f[z]){f[y]=f[z]=0;st.push_back({m,(int)y,(int)z});rec(m-1);st.pop_back();f[y]=f[z]=1; if(stop())break;}}}
  if(stop())break;}
 f[m]=1;}
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]);cap=atoll(v[3]);nodecap=atoll(v[4]);pr=c>5;
 for(n=a;n<=b;n++){f.assign(n+1,1);cnt=nodes=0;rec(n);printf("%d %lld%s\n",n,cnt,(cap&&cnt>=cap)?"+":(nodecap&&nodes>=nodecap)?" (search cut off)":"");fflush(stdout);}}
