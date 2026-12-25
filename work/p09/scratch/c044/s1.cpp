// arXiv 2606.18234: exhaustive search for "bad" multisets mod n^2 (entries not divisible by n)
// mode 0: Conj 1.2 s_1(n)=2n+1: bad = no n-subset with sum = 0 mod n, != 0 mod n^2 ; report max bad size
// mode 1: Conj 1.1(i): 2n-1 elements, bad = no subset of size n or n+1 with that property
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n,N,mode,K; u full,mult; long long nodes=0; int best=0; vector<int> cur,bestv;
u rot(u x,int v){ return v? (((x<<v)|(x>>(N-v)))&full):x;}
bool good(u*r){ if((r[n]&mult)) return true; if(mode==1 && (r[n+1]&mult)) return true; return false;}
void dfs(int start,int len,u*r){
  nodes++;
  if(len>best){best=len;bestv=cur;}
  if(len==K) return;
  int top=n+1;
  for(int v=start;v<N;v++){ if(v%n==0) continue;
    if(len==0 && v!=1 && false) continue;
    u s[12]; memcpy(s,r,sizeof(u)*(top+1));
    for(int c=top;c>=1;c--) s[c]|=rot(s[c-1],v);
    if(good(s)) continue;
    cur.push_back(v); dfs(v,len+1,s); cur.pop_back();
  }
}
int main(int argc,char**argv){ n=atoi(argv[1]); mode=atoi(argv[2]); N=n*n; full=(N==64)?~0ULL:((1ULL<<N)-1);
  mult=0; for(int j=n;j<N;j+=n) mult|=1ULL<<j;
  K = mode==0? 2*n+1 : 2*n-1;
  u r[12]={0}; r[0]=1;
  // symmetry: first element can be normalised? use units: WLOG multiset contains... skip, but first elem minimal => any start
  dfs(1,0,r);
  printf("n=%d mode=%d maxbad=%d (target %s) nodes=%lld example:",n,mode,best,mode==0?"<=2n":"<2n-1",nodes);
  for(int x:bestv)printf(" %d",x);puts("");
}
