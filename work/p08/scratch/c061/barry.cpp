// greedy N-quasi-barrycade: run each row until its smallest unused number is a-1 and nothing larger than a is used
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int main(int c,char**v){int R=atoi(v[1]);u LIM=strtoull(v[2],0,10);vector<u>S(LIM/64+1);auto get=[&](u x){return S[x>>6]>>(x&63)&1;};
 vector<vector<u>> rows;u a=1;int maxr=0;vector<u>N;double worst=0;
 for(int r=1;r<=R;r++){while(get(a))a++; vector<char>used(1<<21);used[a]=1;u s=a,lo=1,top=a,step=1,blocks=0,lastblock=0,lastskipabove=0,skmax=0;vector<u>P{a};bool usedam=false;
  while(true){while(used[lo])lo++; if(lo==a-1&&top==a&&step==a-1&&r>1)break; if(r==1||r==3||step>3*a){ if(r!=1&&r!=3)printf("row %d not clean\n",r); break;}
   u x=lo;while(used[x]||get(s+x)){if(!used[x]){blocks++;lastblock=step;}x++;}
   if(x==a-1&&r>3)usedam=true; skmax=max(skmax,x-lo); used[x]=1;s+=x;top=max(top,x);P.push_back(s);step++;}
  for(u p:P)if(p<LIM)S[p>>6]|=1ull<<(p&63);
  // continue the tail: append top+1, top+2, ... (checked free) 
  if(r==1||r==3){ // rows 1: T_m ; row 3: tail T_m-2 after (4,3,1,5,6..)
    if(r==1){u t=1;for(u m=2;t<LIM;m++){t+=m;if(t<LIM)S[t>>6]|=1ull<<(t&63);}}
    else {S[(P.back())>>6]&=~0ull; for(u p:P)S[p>>6]&=~(1ull<<(p&63)); S[4>>6]|=1ull<<4;S[0]|=1ull<<7;S[0]|=1ull<<8;u t=8;for(u m=5;;m++){t+=m;if(t>=LIM)break;S[t>>6]|=1ull<<(t&63);}}
  } else {u t=s;for(u m=a+1;;m++){t+=m;if(t>=LIM)break; if(get(t)){printf("row %d tail blocked at m=%llu\n",r,m);break;}S[t>>6]|=1ull<<(t&63);}}
  if(r<8||r%25==0)printf("r=%d a=%llu a/r^2=%.3f blocks=%llu lastblock step=%llu (a-last=%lld) maxskip=%llu skip/sqrt(a)=%.2f used a-1:%d\n",r,a,(double)a/r/r,blocks,lastblock,(long long)(a-lastblock),skmax,skmax/sqrt((double)a),usedam),fflush(stdout);
  worst=max(worst,skmax/sqrt((double)a)); if(usedam)printf("row %d used a-1\n",r);
  if((a+2)*(a+3)/2>LIM){puts("limit");break;}
 } printf("worst skip/sqrt a %.2f\n",worst);}
