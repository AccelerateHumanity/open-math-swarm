// Brouwer et al. recurrence for f(q,r); track diagonal f(q,q) and P-positions [p,p,r] (constant row value p)
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64;
int main(int c,char**v){int N=atoi(v[1]);int W=((int)(N*1.85)+80)/256*4+4;
 u64*C=(u64*)aligned_alloc(64,((size_t)(N+1)*W*8+63)/64*64);memset(C,0,(size_t)(N+1)*W*8);
 vector<u64> D(W,0),R(W); D[0]=1; // bit0 = value 0 blocked
 vector<int> diag(N+1),cst(N+1,0);
 for(int r=0;r<=N;r++){ R=D; int prev=INT_MAX; bool con=false;
  for(int q=r;q<=N;q++){ int f; u64*cq=C+(size_t)q*W;
    if(con){f=prev; }
    else { int w=0; while(w<W&&!~(cq[w]|R[w]))w++; if(w>=W){fprintf(stderr,"overflow\n");return 1;} f=w*64+__builtin_ctzll(~(cq[w]|R[w])); }
    if(q==r){diag[r]=f;D[f>>6]|=1ull<<(f&63);}
    if(!con){R[f>>6]|=1ull<<(f&63);}
    cq[f>>6]|=1ull<<(f&63);
    prev=f; if(!con&&f<q+1){con=true;cst[r]=f;}
  }}
 // [p,p,r] : f(q,r)=p<q+1 (i.e. const) ; record valid when p<=N
 const double s2=sqrt(2.0);
 FILE*o=fopen(v[2],"w");for(int r=0;r<=N;r++)fprintf(o,"%d %d %d\n",r,diag[r],cst[r]);fclose(o);
}
