// independent check: layered DP, one opening at a time, delta-compressed rows
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned u32;
ll B[40][40];
struct Layer{int m; vector<ll> base; vector<u32> off; vector<uint16_t> d16; vector<u32> d32;};
ll W(int n,int op){
  int N=n-1,S=n*(n+1)/2; vector<int> v; for(int i=1;i<=n;i++) if(i!=op) v.push_back(i);
  Layer P; P.m=0; P.base={0}; P.off={0,0};
  // m=0: formula W=d for d>=0=sumR everywhere
  static ll buf[1200],b1[600],b2[600],w[600];
  for(int m=1;m<=N;m++){
    Layer Q; Q.m=m; ll cnt=B[N][m]; Q.base.resize(cnt); Q.off.resize(cnt+1);
    bool wide=m>=15, pw=m-1>=15;
    // pass 1: sizes
    u32 mask=(1u<<m)-1; ll tot=0;
    for(ll r=0;r<cnt;r++){ int s=0; for(u32 t=mask;t;t&=t-1) s+=v[__builtin_ctz(t)];
      int sC=S-s,l=min(sC,s),p=sC&1; int k=l>=p?(l-p)/2+1:1; Q.off[r]=tot; tot+=k-1; if(tot>4000000000LL)abort();
      if(r+1<cnt){u32 c=mask&-mask,q=mask+c; mask=(((q^mask)>>2)/c)|q;} }
    Q.off[cnt]=tot; if(wide)Q.d32.resize(tot); else Q.d16.resize(tot);
    mask=(1u<<m)-1; ll lim=2LL<<m;
    for(ll r=0;r<cnt;r++){
      int pos[32],i=0,s=0; for(u32 t=mask;t;t&=t-1){pos[i]=__builtin_ctz(t); s+=v[pos[i]]; i++;}
      int sC=S-s,p=sC&1,k=Q.off[r+1]-Q.off[r]+1;
      for(int j=0;j<k;j++)b1[j]=b2[j]=-1;
      // child rank: below keep index, above shift down
      ll hi=0; for(int a=0;a<m;a++) hi+=B[pos[a]][a]; // all shifted
      ll lo=0;
      for(int a=0;a<m;a++){
        hi-=B[pos[a]][a]; ll cr=lo+hi; lo+=B[pos[a]][a+1];
        int c=v[pos[a]],p2=(p+c)&1; int kk=P.off[cr+1]-P.off[cr]+1;
        int need=(p+2*(k-1)+c-p2)/2+1; // entries for d up to dmax+c
        ll*z=buf+600; ll x=P.base[cr]; z[0]=x; int g=min(kk,need); u32 o=P.off[cr];
        if(pw) for(int j=1;j<g;j++) z[j]=x+=P.d32[o+j-1]; else for(int j=1;j<g;j++) z[j]=x+=P.d16[o+j-1];
        for(int j=g;j<need;j++) z[j]=(ll)(p2+2*j)<<(m-1);
        if(s-c==0) z[0]=(ll)p2<<(m-1);
        // negatives: value d=p2+2j, j<0 -> -d=p2+2j', j'=-j-p2
        int nm=(c+1)/2+1; for(int j=1;j<=nm;j++) z[-j]=z[j-p2];
        const ll*u=z+(p+c-p2)/2,*t=z+(p-c-p2)/2; // exact divisions (even)
        for(int j=0;j<k;j++){b1[j]=max(b1[j],u[j]);}
        for(int j=0;j<k;j++){b2[j]=max(b2[j],t[j]);}
      }
      for(int j=0;j<k;j++)w[j]=b1[j]+b2[j];
      Q.base[r]=w[0]; u32 o=Q.off[r];
      for(int j=1;j<k;j++){ll e=w[j]-w[j-1]; if(e<0||e>lim||(!wide&&e>65535)){puts("RANGE");abort();} if(wide)Q.d32[o+j-1]=e; else Q.d16[o+j-1]=e;}
      if(r+1<cnt){u32 c=mask&-mask,q=mask+c; mask=(((q^mask)>>2)/c)|q;} }
    P=move(Q);
  }
  // state d=op (sC=op)
  int p=op&1; ll x=P.base[0]; int k=P.off[1]-P.off[0]+1,j=(op-p)/2; 
  if(j>=k) return (ll)op<<N;
  for(int i=0;i<j;i++) x+=(N>=15)?P.d32[i]:P.d16[i]; return x;
}
int main(int c,char**a){for(int i=0;i<40;i++){B[i][0]=1;for(int j=1;j<40;j++)B[i][j]=i?B[i-1][j-1]+B[i-1][j]:0;}
 for(int n=atoi(a[1]);n<=atoi(a[2]);n++){printf("%d:",n);for(int o=1;o<=n;o++){ll s=n*(n+1)/2;printf(" %lld",((s<<(n-1))+W(n,o))/2);fflush(stdout);}puts("");fflush(stdout);}}
