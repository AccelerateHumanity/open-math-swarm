// Search for violations of Problem 6 (arXiv:2510.24280v2).
// usage: search k H lo hi  : all k-subsets with lo<=max<=hi, gcd 1, heaps <= H
// prints each violating set with its first violating heap, setting X and player.
// optional 5th argument: 1 = test only FvA->AvA, 2 = test only AvF->AvA (default: both)
// conventions (mover type, other type): 0=FvF 1=FvA 2=AvF 3=AvA; dual swaps 1 and 2.
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
int H,XLO=1,XHI=2; vector<int> A[4],B[4]; long cnt=0,viol=0;
void test(const int*s,int k){ cnt++;
  static const int d[4]={0,2,1,3};
  for(int h=0;h<=H;h++){
    for(int X=0;X<4;X++){int D=d[X],b=-1,o=0;bool ant=X>=2;
      for(int i=0;i<k&&s[i]<=h;i++){int u=s[i]+B[D][h-s[i]],v=A[D][h-s[i]];
        if(u>b||(u==b&&(ant?v<o:v>o))){b=u;o=v;}}
      if(b<0)b=0,o=0; A[X][h]=b;B[X][h]=o;}
    for(int X=XLO;X<=XHI;X++) if(A[3][h]>A[X][h]||B[3][h]>B[X][h]){
      viol++; printf("S=");for(int i=0;i<k;i++)printf("%d ",s[i]);
      printf("h=%d %s=(%d,%d) AvA=(%d,%d) FvF=(%d,%d)\n",h,X==1?"FvA":"AvF",A[X][h],B[X][h],A[3][h],B[3][h],A[0][h],B[0][h]);
      return;}
  }}
int k,s[12];
void rec(int i,int mx){ if(i<0){int g=0;for(int j=0;j<k;j++)g=gcd(g,s[j]); if(g==1)test(s,k);return;}
  for(int v=i+1;v<mx;v++){s[i]=v;rec(i-1,v);} }
int main(int c,char**a){k=atoi(a[1]);H=atoi(a[2]);int lo=atoi(a[3]),hi=atoi(a[4]); if(c>5)XLO=XHI=atoi(a[5]);
  for(int X=0;X<4;X++)A[X].resize(H+1),B[X].resize(H+1);
  for(int m=lo;m<=hi;m++){s[k-1]=m;rec(k-2,m);}
  fprintf(stderr,"k=%d max in [%d,%d] H=%d sets=%ld violating=%ld\n",k,lo,hi,H,cnt,viol);}
