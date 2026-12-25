// reads graph6 on stdin; for every connected cubic graph computes the exact
// location-domination number (or, for order > EX, only decides whether <= n/2 - 1).
// args: slack s : prints graphs with gamma >= n/2 - s
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U N[32]; int adjv[32][3];
// DFS: decide LD-set of size <= k. IN,OUT partial assignment.
static long nodes;
bool rec(U in,U out,int k){ nodes++;
  U und=~(in|out)&((n==32)?~0u:((1u<<n)-1));
  // forced checks: find the most constrained violated requirement
  U best=0;int bc=99;
  int nd=0;
  for(U o=out;o;o&=o-1){int v=__builtin_ctz(o);
    if(!(N[v]&in)){U c=N[v]&und;int p=__builtin_popcount(c);if(p==0)return false;nd++;if(p<bc)bc=p,best=c;}
    // pairs: v,w in out sharing at least one neighbour (otherwise separated once dominated)
    for(int a=0;a<3;a++){U m=N[adjv[v][a]]&out&~((2u<<v)-1);
      for(;m;m&=m-1){int w=__builtin_ctz(m);U d=N[v]^N[w];if(d&in)continue;U c=d&und;int p=__builtin_popcount(c);if(!p)return false;if(p<bc)bc=p,best=c;}}
  }
  if(best){ if(k<=0)return false;
    if((nd+2)/3>k)return false;
    // branch: element x in, earlier ones out
    U o=out; for(U c=best;c;c&=c-1){U x=c&-c; if(rec(in|x,o,k-1))return true; o|=x;}
    return false; }
  if(!und) return __builtin_popcount(in)>=0 && k>=0;
  // no violated requirement: decide an undecided vertex; count bound
  // share argument: every outside vertex needs a neighbour; #outside <= sum: |S| singles + rest>=2
  { int s=__builtin_popcount(in)+k; // outside = n-s, edges S->out <=3s ; singles<=s
    if( s + 2*(n-2*s) > 3*s && n-2*s>0) return false; }
  // prefer putting vertex adjacent to set out
  int v=-1,bs=-1; for(U u=und;u;u&=u-1){int x=__builtin_ctz(u);int c=__builtin_popcount(N[x]&(in|out));if(c>bs)bs=c,v=x;}
  if(rec(in,out|1u<<v,k))return true;
  return k>0&&rec(in|1u<<v,out,k-1);
}
bool ok(U in){U out=~in&((1u<<n)-1);U seen[32];int c=0;for(U o=out;o;o&=o-1){U t=N[__builtin_ctz(o)]&in;if(!t)return 0;for(int i=0;i<c;i++)if(seen[i]==t)return 0;seen[c++]=t;}return 1;}
int main(int c,char**a){int s=atoi(a[1]);string L;map<array<int,3>,long>H;
 while(getline(cin,L)){n=L[0]-63;memset(N,0,sizeof N);int b=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((L[1+b/6]-63)>>(5-b%6)&1)N[i]|=1u<<j,N[j]|=1u<<i;
  bool ot=0,ct=0;for(int i=0;i<n;i++){if(__builtin_popcount(N[i])!=3)abort();int t=0;for(U u=N[i];u;u&=u-1)adjv[i][t++]=__builtin_ctz(u);
   for(int j=0;j<i;j++){if(N[i]==N[j])ot=1;if((N[i]|1u<<i)==(N[j]|1u<<j))ct=1;}}
  int g=n/2-s; // smallest value of interest
  int val;
  if(rec(0,0,g-1))val=g-1; else {val=g;while(!rec(0,0,val))val++;}
  int tw=ot*2+ct; H[{n,tw,val}]++;
  if(val>=g)printf("%s n=%d twins=%d gamma=%d%s\n",L.c_str(),n,tw,val,"");
 }
 for(auto&p:H)fprintf(stderr,"n=%d twins(open2,closed1)=%d gamma%s%d count=%ld\n",p.first[0],p.first[1],p.first[2]==p.first[0]/2-s-1?"<=":"=",p.first[2],p.second);
}
