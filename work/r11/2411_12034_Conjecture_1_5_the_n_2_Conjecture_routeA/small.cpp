// For every poset with n elements (natural labelled) and every x: T[y] = # labelings with x->n-1, y->n tangled (computed on P-y),
// A[y] = # labelings of P with x->n whose tracked top label ends (after n-1 promotions) at y.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
// lab: element->label, elements 0..n-1 in mask S with |S|=m. up[v] mask. returns final position of label m
static int runp(int n,U S,int m,const U*up,int*el){ // el[label 0..m-1]=element, token = label m-1
  int e[16];memcpy(e,el,sizeof(int)*m);
  for(int t=0;t<m-1;t++){ // one promotion
    int cur=e[0],pos=0; 
    for(int i=1;i<m;i++){ if(up[cur]>>e[i]&1){ int nx=e[i]; e[i-1]=cur; cur=nx;} else e[i-1]=e[i]; }
    e[m-1]=cur;
  } return e[0]; }
int main(int c,char**v){int n=atoi(v[1]); long bad=0,tot=0,cj=0,eq=0; vector<U> up(n);
 // enumerate downsets for each new element: dn[i] subset of 0..i-1, down closed
 vector<U> dn(n);
 function<void(int)> rec=[&](int i){
  if(i<n){ for(U d=0;d<(1u<<i);d++){bool ok=1;for(int j=0;j<i&&ok;j++)if(d>>j&1&&(dn[j]&~d))ok=0; if(ok){dn[i]=d;rec(i+1);}} return;}
  fill(up.begin(),up.end(),0);for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(dn[b]>>a&1)up[a]|=1u<<b;
  for(int x=0;x<n;x++){ if(!dn[x])continue; int cnt=0; for(int y=0;y<n;y++)if(!dn[y]&&(dn[x]>>y&1))cnt++; if(cnt<2)continue;
   vector<long>A(n),T(n); vector<int>e; for(int i=0;i<n;i++)if(i!=x)e.push_back(i); e.push_back(x);
   do{A[runp(n,0,n,up.data(),e.data())]++;}while(next_permutation(e.begin(),e.end()-1));
   long f=1;for(int i=2;i<=n-2;i++)f*=i; long s=0;
   for(int y=0;y<n;y++)if(!dn[y]&&(dn[x]>>y&1)){ vector<int>g;for(int i=0;i<n;i++)if(i!=x&&i!=y)g.push_back(i);g.push_back(x);
     do{int z=runp(n,0,n-1,up.data(),g.data()); if(up[y]>>z&1)T[y]++;}while(next_permutation(g.begin(),g.end()-1));
     s+=T[y];tot++; if((n-1)*T[y]>A[y]){ if(bad++<5){printf("BAD x=%d y=%d T*(n-1)=%ld A=%ld dn:",x,y,(n-1)*T[y],A[y]);for(U d:dn)printf(" %u",d);puts("");}} if((n-1)*T[y]==A[y])eq++;}
   if(s>=f){cj++;printf("CONJ FAIL\n");}
  }};
 rec(0); printf("n=%d pairs %ld lemma-bad %ld equal %ld conjbad %ld\n",n,tot,bad,eq,cj);}
