// Exhaustive check n=6: quotient F_2^4 (16 classes), multiplicity 0..2, M=8. For every multiset compute
// a=sum m, f=4a-e; report max f per a.  Conjecture for n=6 <=> max f <= 32 for 8<a<=14.
#include <bits/stdc++.h>
using namespace std; int B[16][16]; long best[40]; int m[16];
void rec(int i,int a,long f,int*D){ if(i==16){if(f>best[a])best[a]=f;return;}
 int D2[16]; for(int t=0;t<=2;t++){ if(t){ for(int y=0;y<16;y++)D2[y]=D[y]+t*B[i][y]; } else memcpy(D2,D,sizeof D2);
   // f gain for putting t copies at i: t*4 - t*D[i] (copies of same class are orthogonal)
   rec(i+1,a+t,f+t*4-t*D[i],D2);} }
int main(){for(int x=0;x<16;x++)for(int y=0;y<16;y++)B[x][y]=__builtin_parity(((x>>2)&y&3)^((y>>2)&x&3));
 for(auto&b:best)b=LONG_MIN;int D[16]={0};rec(0,0,0,D);for(int a=0;a<=32;a++)printf("a=%d maxf=%ld\n",a,best[a]);}
