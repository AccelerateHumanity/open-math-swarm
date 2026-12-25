// Grundy values of all spiders with at most N arms of length at most L; prints n -> G(n arms of length l), i.e. T(n,1^{l-1})
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int main(int c,char**v){int L=atoi(v[1]),N=atoi(v[2]);
 static U C[80][80];for(int i=0;i<80;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 vector<int>P(L+3);P[0]=0;P[1]=1;for(int n=2;n<=L+1;n++){U s=1ull<<P[n-2];for(int i=1;i+1<n;i++)s|=1ull<<(P[i-1]^P[n-i-2]);P[n]=__builtin_ctzll(~s);}
 U tot=C[L+N][N];fprintf(stderr,"%llu states\n",tot);vector<unsigned char>f(tot);
 vector<int>a(N,0);// descending
 auto R=[&](int i,int x)->U{return x?C[x+N-1-i][N-i]:0;};
 for(U r=0;r<tot;r++){
  int X=0,Y=0;for(int x:a)X^=P[x],Y^=x?P[x-1]:0;U s=1ull<<Y;
  // suffix sums for shifting
  for(int i=0;i<N;i++){int x=a[i];if(!x)break;if(i+1<N&&a[i+1]==x)continue; // last copy of this length
    s|=1ull<<(X^P[x]^(x>1?P[x-2]:0));
    U base=r-R(i,x);int j=i; // slide new length y down past later arms
    for(int y=x-2;y>=-1;y--){int z=y<0?0:y;while(j+1<N&&a[j+1]>z){base=base-R(j+1,a[j+1])+R(j,a[j+1]);j++;}
      // y=pos-2 for pos=y+2<=x gives rest x-pos-1; (pos==x -> 0)
      if(y>=0){int pos=y+2;s|=1ull<<(f[base+R(j,y)]^(x>pos?P[x-pos-1]:0));}}
  }
  f[r]=__builtin_ctzll(~s);
  // successor in lexicographic order
  int i=N-1;while(i>0&&a[i]==a[i-1])i--;a[i]++;for(int k=i+1;k<N;k++)a[k]=0;
 }
 for(int l=2;l<=L;l++){printf("L=%d:",l);U r=0;
  for(int n=1;n<=N;n++){U q=0;for(int i=0;i<n;i++)q+=R(i,l);printf(" %d",f[q]);}puts("");}
}
