// Tests |D*(C)| <= |C|+|Stab C|, D*(C)={y: for all c in C, c+y in C or c-y in C}, for all C containing 0 in a finite abelian group
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int main(int k,char**v){vector<int> m;int n=1;for(int i=1;i<k;i++){m.push_back(atoi(v[i]));n*=m.back();}
 auto add=[&](int a,int b,int s){int r=0,p=1;for(int q:m){int x=((a%q)+(s*(b%q))+q)%q;r+=p*x;p*=q;a/=q;b/=q;}return r;};
 vector<vector<int>> A(n,vector<int>(n)),S=A;for(int i=0;i<n;i++)for(int j=0;j<n;j++){A[i][j]=add(i,j,1);S[i][j]=add(i,j,-1);}
 // shift tables by 8-bit chunks
 vector<vector<array<U,256>>> T(n,vector<array<U,256>>(4));
 for(int g=0;g<n;g++)for(int b=0;b<4;b++)for(int x=0;x<256;x++){U r=0;for(int i=0;i<8;i++)if(x>>i&1&&8*b+i<n)r|=1u<<A[8*b+i][g];T[g][b][x]=r;}
 auto sh=[&](U c,int g){return T[g][0][c&255]|T[g][1][c>>8&255]|T[g][2][c>>16&255]|T[g][3][c>>24];};
 vector<int> neg(n);for(int i=0;i<n;i++)neg[i]=S[0][i];
 long bad=0,eq=0;for(U h=0;h<(1u<<(n-1));h++){U c=2*h+1;int d=0,st=0;for(int y=0;y<n;y++){U p=sh(c,y);if(p==c)st++;if(!(c&~(p|sh(c,neg[y]))))d++;}
  int w=__builtin_popcount(c)+st;if(d>w){if(bad++<3){printf("BAD |D|=%d |C|=%d st=%d C=",d,w-st,st);for(int i=0;i<n;i++)if(c>>i&1)printf("%d ",i);puts("");}}eq+=d==w;}
 for(int q:m)printf("%d ",q);printf(": bad=%ld eq=%ld\n",bad,eq);}
