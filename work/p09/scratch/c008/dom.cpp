// Keough-Shane: |down(N_G)|+|down(N_Gbar)| >= 2(2^a+2^b-2); reads graph6
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int main(){string s;map<long,long>h;map<long,vector<string>>ex;while(getline(cin,s)){int n=s[0]-63;vector<int>N(n,0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)N[i]|=1<<j,N[j]|=1<<i;
 int F=(1<<n)-1;long t=0;for(int c=0;c<2;c++){static u B[1024];int W=max(1,(1<<n)/64);fill(B,B+W,0);for(int i=0;i<n;i++){int x=c?F&~N[i]&~(1<<i):N[i];B[x>>6]|=1ull<<(x&63);}
 static const u m[6]={0x5555555555555555,0x3333333333333333,0x0f0f0f0f0f0f0f0f,0x00ff00ff00ff00ff,0x0000ffff0000ffff,0xffffffff};
 for(int b=0;b<min(n,6);b++)for(int w=0;w<W;w++)B[w]|=(B[w]>>(1<<b))&m[b];
 for(int b=6;b<n;b++)for(int w=0;w<W;w++)if(!(w>>(b-6)&1))B[w]|=B[w|1<<(b-6)];
 for(int w=0;w<W;w++)t+=__builtin_popcountll(B[w]);}
 long sl=t-2*((1L<<(n/2))+(1L<<(n-n/2))-2);h[sl]++;if(ex[sl].size()<4)ex[sl].push_back(s);}
 int c=0;for(auto&p:h){printf("slack %ld count %ld",p.first,p.second);for(auto&e:ex[p.first])printf(" %s",e.c_str());puts("");if(++c>4)break;}}
