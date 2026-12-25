// random graphs with a semiregular group of automorphisms (k orbits), order 11..23: NT-balanced but not ultra?
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; mt19937_64 R;
int main(int c,char**v){R.seed(atoi(v[1]));double T=atof(v[2]);map<int,array<long,3>> st;time_t t0=time(0);map<int,int> pr;
for(long it=0;(it&1023)||time(0)-t0<T;it++){int m=2+R()%10,k=2+R()%5;int n=m*k;if(n<11||n>23||m<3)continue;
 bool dih=m%2==0&&m>=6&&(R()&1);int h=m/2;
 auto mul=[&](int a,int b){if(!dih)return (a+b)%m;int i=a%h,s=a/h,j=b%h,t=b/h;return ((s?i-j+h:i+j)%h)+h*(s^t);};
 double p=0.05+0.45*(R()%1000)/1000; if(R()&1)p=min(p,3.5/n);U A[64]={0};
 auto e=[&](int a,int b){A[a]|=1ULL<<b;A[b]|=1ULL<<a;};
 for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int s=0;s<m;s++){if(i==j&&!s)continue;if((R()%1000000)<p*1e6)for(int g=0;g<m;g++)e(i*m+g,j*m+mul(g,s));}
 static int d[64][64];int diam=0;bool con=true;for(int u=0;u<n&&con;u++){U seen=1ULL<<u,f=seen;int l=0;while(f){U g=0;for(U t=f;t;t&=t-1){int x=__builtin_ctzll(t);d[u][x]=l;g|=A[x];}f=g&~seen;seen|=f;l++;}diam=max(diam,l-1);if(seen!=(1ULL<<n)-1)con=false;}
 if(!con)continue;st[n][0]++;bool ok=true,ul=true;
 for(int a=0;a<n&&ok;a+=m)for(int b=0;b<n&&ok;b++){int H[129]={0},q=0;for(int x=0;x<n;x++){int z=d[a][x]-d[b][x];q+=(z>0)-(z<0);H[64+z]++;}if(q)ok=false;else for(int i=1;i<64;i++)if(H[64+i]!=H[64-i])ul=false;}
 if(!ok)continue;st[n][1]++;if(ul)continue;st[n][2]++;if(pr[n]++<2){printf("HIT n=%d m=%d dih=%d diam=%d edges:",n,m,dih,diam);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(A[a]>>b&1)printf(" %d-%d",a,b);puts("");fflush(stdout);}}
for(auto&[n,a]:st)printf("n=%d connected samples %ld NT %ld nonultra %ld\n",n,a[0],a[1],a[2]);}
