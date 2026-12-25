// appends the S6-canonical code to each leaf (code, ordertype) -> (code, ot, canon)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int main(){int T6[20][3],I6[6][6][6],c=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){T6[c][0]=i;T6[c][1]=j;T6[c][2]=k;I6[i][j][k]=c++;}
 static U tab[720][5][256]; int p[6]={0,1,2,3,4,5},q0=0;
 do{ static U one[20][4]; for(int t=0;t<20;t++){int q[3]={p[T6[t][0]],p[T6[t][1]],p[T6[t][2]]};int s[3]={q[0],q[1],q[2]};sort(s,s+3);int a=I6[s[0]][s[1]][s[2]];one[t][0]=0;for(int x=0;x<3;x++)one[t][1+x]=(U)(1+(find(s,s+3,q[x])-s))<<(2*a);}
  for(int b=0;b<5;b++)for(int v=0;v<256;v++){U r=0;for(int k=0;k<4;k++)r|=one[4*b+k][(v>>(2*k))&3];tab[q0][b][v]=r;} q0++;}while(next_permutation(p,p+6));
 FILE*f=fopen("/root/lab/tmp/leaves6.bin","rb"),*g=fopen("/root/lab/tmp/leaves6c.bin","wb");U r[2];
 while(fread(r,8,2,f)==2){U m=~0ull;for(int q=0;q<720;q++){U x=0;for(int b=0;b<5;b++)x|=tab[q][b][(r[0]>>(8*b))&255];m=min(m,x);}U w[3]={r[0],r[1],m};fwrite(w,8,3,g);}
}
