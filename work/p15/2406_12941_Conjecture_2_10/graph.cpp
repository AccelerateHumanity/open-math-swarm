// visibility graphs: car i sees set N(i) of earlier cars. R_G(n)=#prefs with no failure. test antitone in edges
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int m,n;
int main(int c,char**v){m=atoi(v[1]);n=atoi(v[2]);int E=m*(m-1)/2;vector<ll>R(1<<E);
 for(int G=0;G<(1<<E);G++){int N[8];int b=0;for(int i=0;i<m;i++){N[i]=(G>>b)&((1<<i)-1);b+=i;}
  int pos[8];function<ll(int)>f=[&](int i)->ll{if(i==m)return 1;int occ=0;for(int j=0;j<i;j++)if(N[i]>>j&1)occ|=1<<pos[j];
   ll r=0;int a=0;for(int s=1;s<=n;s++){a++;if(occ>>s&1)continue;pos[i]=s;r+=a*f(i+1);a=0;}return r;};R[G]=f(0);}
 int bad=0,nest=0;for(int G=0;G<(1<<E);G++)for(int e=0;e<E;e++)if(!(G>>e&1)&&R[G|1<<e]>R[G]){
   if(bad++<6){printf("m%d n%d edge%d R %lld -> %lld :",m,n,e,R[G],R[G|1<<e]);int b=0;for(int i=0;i<m;i++){printf(" N%d={",i+1);for(int j=0;j<i;j++)if((G>>(b+j))&1)printf("%d",j+1);printf("}");b+=i;}int q=0,k=0;for(int i=0;i<m;i++)for(int j=0;j<i;j++,k++)if(k==e)printf(" add %d sees %d",i+1,j+1);puts("");}}
 printf("m=%d n=%d graphs %d bad %d\n",m,n,1<<E,bad);}
