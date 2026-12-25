// count alternating orders whose stable sets are all independent in binary [I|M]; reads dump.py lines
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
int R,e[2][8];u64 cnt;
// S as 128-bit set (R<=7)
struct BS{u64 w[2];};
static bool tst(const BS&s,int x){return s.w[x>>6]>>(x&63)&1;}
static BS xorshift(const BS&s,int x){BS n{{0,0}};for(int y=0;y<128;y++)if(tst(s,y)){int z=y^x;n.w[z>>6]|=1ull<<(z&63);}return n;}
void go(int side,int pos,int ua,int ub,BS s1,BS s2){
 if(pos==2*R){cnt++;return;}int u[2]={ua,ub};
 for(int i=0;i<R;i++)if(!(u[side]>>i&1)){int x=e[side][i];if(tst(s2,x))continue;
  BS t=xorshift(s2,x);BS n{{s1.w[0]|t.w[0],s1.w[1]|t.w[1]}};
  go(1-side,pos+1,side?ua:ua|1<<i,side?ub|1<<i:ub,n,s1);}}
int main(){string line;map<int,pair<u64,string>>mn;map<int,int>num;
 while(getline(cin,line)){istringstream is(line);int n;is>>n>>R;for(int i=0;i<R;i++){e[0][i]=1<<i;is>>e[1][i];}
  cnt=0;BS z{{1,0}};go(0,0,0,0,z,z);go(1,0,0,0,z,z);num[n]++;
  if(!mn.count(n)||cnt<mn[n].first)mn[n]={cnt,line};}
 for(auto&p:mn)printf("n=%d instances=%d min_good_orders=%llu of %llu : %s\n",p.first,num[p.first],p.second.first,0ull,p.second.second.c_str());}
