// oriented patterns on 6 points (3 bits per triple: obtuse digit + 4*ccw), S6-canonical, with mirror images
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int main(){int T6[20][3],I6[6][6][6],c=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){T6[c][0]=i;T6[c][1]=j;T6[c][2]=k;I6[i][j][k]=c++;}
 static U tab[720][5][4096]; int p[6]={0,1,2,3,4,5},q0=0;
 do{ static U one[20][8]; for(int t=0;t<20;t++){int q[3]={p[T6[t][0]],p[T6[t][1]],p[T6[t][2]]};int s[3]={q[0],q[1],q[2]};sort(s,s+3);int a=I6[s[0]][s[1]][s[2]];int par=(q[0]>q[1])^(q[0]>q[2])^(q[1]>q[2]);
   for(int o=0;o<2;o++)for(int d=0;d<4;d++){int e=d?1+int(find(s,s+3,q[d-1])-s):0;one[t][d|(o<<2)]=(U)(e|((o^par)<<2))<<(3*a);}}
  for(int b=0;b<5;b++)for(int v=0;v<4096;v++){U r=0;for(int k=0;k<4;k++)r|=one[4*b+k][(v>>(3*k))&7];tab[q0][b][v]=r;} q0++;}while(next_permutation(p,p+6));
 vector<U> ot; ifstream m("/root/lab/tmp/ot6.txt");U x;while(m>>x)ot.push_back(x);
 FILE*f=fopen("/root/lab/tmp/leaves6.bin","rb");U r[2];vector<U> out; U all=0;for(int t=0;t<20;t++)all|=4ull<<(3*t);
 while(fread(r,8,2,f)==2){U h=ot[r[1]];for(int t=0;t<20;t++)h|=((r[0]>>(2*t))&3)<<(3*t);
  for(int z=0;z<2;z++){U g=z?h^all:h,m=~0ull;for(int q=0;q<720;q++){U y=0;for(int b=0;b<5;b++)y|=tab[q][b][(g>>(12*b))&4095];m=min(m,y);}out.push_back(m);}}
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());FILE*g=fopen("/root/lab/tmp/H6o.bin","wb");fwrite(out.data(),8,out.size(),g);printf("oriented classes %zu\n",out.size());}
