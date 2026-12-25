// Independent enumeration: count leaves by (genus,type) by walking the semigroup tree (elements kept as 128-bit set).
#include <cstdio>
#include <cstdlib>
typedef unsigned __int128 B; int G; long long n[64],lv[64],l[64][64];
static inline bool in(B L,int x){return (L>>x)&1;}
static void go(B L,int F,int m,int g){ n[g]++; bool leaf=true;
  for(int x=F+1;x<=F+m;x++){ bool gen=true; for(int a=m;2*a<=x;a++) if(in(L,a)&&in(L,x-a)){gen=false;break;}
    if(gen){ leaf=false; if(g==G) break; go(L&~((B)1<<x),x,x==m?m+1:m,g+1);} }
  if(leaf&&g){ lv[g]++; int t=0; for(int p=1;p<=F;p++) if(!in(L,p)){ bool ok=true; for(int s=m;s<=F-p;s++) if(in(L,s)&&!in(L,p+s)){ok=false;break;} t+=ok;} l[g][t]++; 
    if(g==33&&t>15){ printf("genus 33 type %d gaps:",t); for(int x=1;x<=F;x++) if(!in(L,x)) printf(" %d",x); puts("");} } }
int main(int c,char**v){ G=atoi(v[1]); go(~(B)0,0,1,0);
  for(int g=1;g<=G;g++){int mx=0; for(int t=0;t<64;t++) if(l[g][t]) mx=t; int q=g/4,r=g%4,b=r<2?2*q-1:r==2?2*q:2*q+1;
   printf("g=%d n=%lld leaves=%lld maxtype=%d count=%lld bound=%d %s\n",g,n[g],lv[g],mx,l[g][mx],b,g>1&&mx>b?"VIOLATED":"");}}
