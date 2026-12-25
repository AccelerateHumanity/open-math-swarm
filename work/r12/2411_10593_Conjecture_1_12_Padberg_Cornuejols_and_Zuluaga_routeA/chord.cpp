#include "bb.h"
// Chord model: circle with 2N points, N chords forming a perfect matching, each drawn inside or outside, no crossings on a side.
// Rows: constant row + one row per chord (side of the chord on which each of the 2N arcs lies). Compare with all column-maximal BB matrices, k=N+1.
int main(int c,char**v){int k=atoi(v[1]),R=2*(k-1);
 std::set<vector<unsigned long>> ch,all;long gen=0,notbb=0,noncan=0;
 vector<int> mt(R,-1),sd(R,0);vector<array<int,3>> cs;
 function<void()> rec=[&](){int a=0;while(a<R&&mt[a]>=0)a++;if(a==R){gen++;Mat T(1,0);for(auto&q:cs){int m=0;for(int x=q[0];x<q[1];x++)m|=1<<x;T.push_back(m);}
    if(!inBB(T,R))notbb++;Mat B(R,0);for(int i=0;i<k;i++)for(int j=0;j<R;j++)if(T[i]>>j&1)B[j]|=1<<i;ch.insert(canon(B,k));return;}
   for(int b=a+1;b<R;b++)if(mt[b]<0)for(int s=0;s<2;s++){bool ok=true;for(auto&q:cs)if(q[2]==s&&q[0]<a&&a<q[1]&&q[1]<b)ok=false;if(!ok)continue;mt[a]=b;mt[b]=a;cs.push_back({a,b,s});rec();cs.pop_back();mt[a]=mt[b]=-1;}};
 rec();printf("k=%d chord systems %ld not BB %ld classes %zu\n",k,gen,notbb,ch.size());fflush(stdout);
 if(k>7)return 0;
 vector<Mat> cur={{0}};
 for(int r=2;r<=R+1;r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;long mx=0;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}bool e=false;
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;e=true;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}
   if(!e){mx++;if(r==R+1)all.insert(canon(B,k));}}
  if(mx)printf(" column-maximal with %d columns: %ld\n",r-1,mx);cur=nx;}
 long in=0;for(auto&x:all)in+=ch.count(x);printf(" maximal classes %zu, of chord type %ld\n",all.size(),in);}
