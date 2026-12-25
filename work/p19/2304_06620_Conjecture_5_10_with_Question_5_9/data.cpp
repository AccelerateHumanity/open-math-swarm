// asymmetric solutions in Z/e with 0 in S and trivial stabiliser, 1-representative up to units
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; int e; map<vector<int>,int> seen; long cnt=0;
vector<signed char> st;
bool prop(vector<signed char>&s){ // clauses: x,y in S -> x+y in S or x-y in S
 bool ch=true; while(ch){ch=false;
  for(int x=0;x<e;x++)if(s[x]==1)for(int y=0;y<e;y++)if(s[y]!=0){int p=(x+y)%e,q=(x-y+e)%e;
   if(s[p]==1||s[q]==1)continue;
   if(s[p]==0&&s[q]==0){ if(s[y]==1)return false; s[y]=0;ch=true;}
   else if(s[y]==1&&s[p]==0){s[q]=1;ch=true;} else if(s[y]==1&&s[q]==0){s[p]=1;ch=true;}
   else if(s[y]==1&&p==q){s[p]=1;ch=true;}
  }} return true;}
void rec(vector<signed char> s){ if(!prop(s))return; int i=0; while(i<e&&s[i]>=0)i++;
 if(i==e){ for(int p=1;p<e;p++)if(e%p==0){bool ok=true;for(int j=0;j<e;j++)if(s[j]!=s[(j+p)%e])ok=false;if(ok)return;}
  cnt++; vector<int> best; for(int k=1;k<e;k++)if(__gcd(k,e)==1){vector<int>v;for(int j=0;j<e;j++)if(s[j])v.push_back(j*k%e);sort(v.begin(),v.end());if(best.empty()||v<best)best=v;}
  seen[best]++;return;}
 auto t=s;t[i]=1;rec(t);s[i]=0;rec(s);}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);for(e=lo;e<=hi;e++){seen.clear();cnt=0;
 for(int a=1;a<e;a++)if(e%a==0){vector<signed char>s(e,-1);s[0]=1;s[a]=1;s[e-a]=0;if(2*a==e)continue;rec(s);}
 printf("e=%d n=%ld classes=%zu\n",e,cnt,seen.size());
 for(auto&p:seen){auto&b=p.first;set<int>B(b.begin(),b.end());printf("  |S|=%zu C={",b.size());for(int j=0;j<e;j++)if(!B.count(j))printf("%d ",j);printf("} A={");for(int j:b)if(!B.count((e-j)%e))printf("%d ",j);puts("}");}
 fflush(stdout);}}
