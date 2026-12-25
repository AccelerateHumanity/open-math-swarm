// CRIM normal and misere Grundy values for all partitions of n<=N. Tests Conj 6 (pair (0,1) iff even-even hook) and Conj 9; records pair statistics.
#include <bits/stdc++.h>
using namespace std; typedef string P;
int main(int c,char**v){int N=atoi(v[1]);vector<unordered_map<P,pair<char,char>>> T(N+1);T[0][""]={0,1};
 map<pair<int,int>,long> last;long bad=0,rank=0,bad9=0;
 for(int n=1;n<=N;n++){T[n].reserve(1000);P p; function<void(int,int)> g=[&](int r,int m){ if(!r){
   unsigned a=0,b=0;auto add=[&](const P&q){int s=0;for(char x:q)s+=x;auto&t=T[s][q];a|=1u<<t.first;b|=1u<<t.second;};
   for(size_t i=0;i<p.size();i++) if(!i||p[i]!=p[i-1]){P q=p;q.erase(i,1);add(q);}
   set<int> ds(p.begin(),p.end()); for(int d:ds){P q=p;for(auto&x:q)if(x>=d)x--;while(q.size()&&!q.back())q.pop_back();add(q);}
   int x=__builtin_ctz(~a),y=__builtin_ctz(~b);T[n][p]={x,y};
   bool hook=(p.size()<2||p[1]==1); bool ee=hook&&p[0]%2==0&&p.size()%2==0;
   if(((x==0&&y==1))!=ee){bad++; if(bad<5){printf("bad6 n=%d:",n);for(char z:p)printf(" %d",z);puts("");}}
   if(x==0&&((p[0]-p.size())%2))rank++;
   if((x!=y))last[{x,y}]=n*1L; return;}
  for(int k=min(r,m);k;k--){p.push_back(k);g(r-k,k);p.pop_back();}};
  g(n,n); 
  // staircase
  }
 printf("N=%d bad6=%ld rankviol=%ld\n",N,bad,rank);for(auto&k:last)printf("pair(%d,%d) last n=%ld\n",k.first.first,k.first.second,k.second);
}
