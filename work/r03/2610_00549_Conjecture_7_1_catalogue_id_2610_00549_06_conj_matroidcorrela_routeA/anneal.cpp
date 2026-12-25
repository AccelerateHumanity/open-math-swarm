// anneal over GF(p) matrices: maximise bad/good over ordered partitions (A,B) of S into independent sets
// good = #(A spans e,f ; B neither), bad = #(A spans e not f ; B spans f not e)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int p,r,s; mt19937_64 R; int inv_[16];
typedef array<int8_t,10> V; // vectors
static uint8_t flag_[1<<18];
struct Mat{ V v[20]; }; // 0..s-1, e=s, f=s+1
int mulT[16][16], subT[16][16];
void rec(int i,int cnt,int mask,V*w){
  if(i==s){ bool e=true,f=true; for(int k=0;k<r;k++){ if(w[s][k])e=false; if(w[s+1][k])f=false;} flag_[mask]=1|(e?2:0)|(f?4:0); return;}
  rec(i+1,cnt,mask,w);
  if(cnt==r) return; int pv=-1; for(int k=0;k<r;k++) if(w[i][k]){pv=k;break;}
  if(pv<0) return; V w2[20]; int iv=inv_[w[i][pv]];
  for(int j=i+1;j<s+2;j++){ w2[j]=w[j]; int c=mulT[w[j][pv]][iv]; if(c) for(int k=0;k<r;k++) w2[j][k]=subT[w[j][k]][mulT[c][w[i][k]]]; }
  rec(i+1,cnt+1,mask|1<<i,w2);
}
long G,B;
void eval(Mat&m){ memset(flag_,0,1<<s); V w[20]; copy(m.v,m.v+s+2,w); rec(0,0,0,w); G=B=0; int F=(1<<s)-1;
 for(int a=0;a<=F;a++){int x=flag_[a],y=flag_[F^a]; if(!x||!y)continue; if(x==7&&y==1)G++; if(x==3&&y==5)B++; } }
int main(int c,char**a){ p=atoi(a[1]);r=atoi(a[2]);s=atoi(a[3]);R.seed(atoi(a[4])); double T=atof(a[5]);
 for(int i=0;i<p;i++)for(int j=0;j<p;j++){mulT[i][j]=i*j%p;subT[i][j]=(i-j+p)%p; if(i*j%p==1)inv_[i]=j;}
 auto rnd=[&](int n){return (int)(R()%n);}; auto t0=time(0); double best=-1; long evals=0; map<double,int> hist; long bestpos=0;
 while(time(0)-t0<T){ Mat m; for(auto&v:m.v){v.fill(0);} double dens=0.15+0.7*(rnd(100)/100.); for(int j=0;j<s+2;j++)for(int k=0;k<r;k++) m.v[j][k]=(rnd(1000)<dens*1000)?1+rnd(p-1):0;
  eval(m);evals++; auto sc=[&]{ if(!B) return -0.5+ (G?0:-0.5); return (double)B/(G+1e-9);}; double cur=sc(); int L=2500; double run=cur;
  for(int it=0;it<L&&time(0)-t0<T;it++){ double temp=0.15*(1-(double)it/L)+0.005; Mat n=m; int nm=1+rnd(2); while(nm--){int j=rnd(s+2); int k=rnd(4);
     if(k==0) n.v[j][rnd(r)]=rnd(p); else if(k==1){int l=rnd(s+2); int q=1+rnd(p-1); for(int t=0;t<r;t++)n.v[j][t]=(n.v[j][t]+q*n.v[l][t])%p;}
     else if(k==2){ n.v[j].fill(0); int q=1+rnd(4); while(q--){int l=rnd(s+2); int cc=1+rnd(p-1); for(int t=0;t<r;t++)n.v[j][t]=(n.v[j][t]+cc*m.v[l][t])%p;}}
     else {int l=rnd(s+2); swap(n.v[j],n.v[l]);}}
   eval(n);evals++; double z=sc();
   if(B>G){ printf("COUNTEREXAMPLE p%d r%d s%d G=%ld B=%ld\n",p,r,s,G,B); for(int j=0;j<s+2;j++){for(int k=0;k<r;k++)printf("%d",n.v[j][k]);printf(" ");}puts("");fflush(stdout);return 0;}
   if(B<G) if(z>best){best=z;}
   if(z>=cur||exp((z-cur)/temp)>(R()%1000000)/1e6){m=n;cur=z;} run=max(run,cur);} hist[run]++; }
 printf("p%d r%d s%d evals %ld best<1 %.5f runs@1: %d of",p,r,s,evals,best,hist.count(1)?hist[1]:0); int tot=0; for(auto&h:hist)tot+=h.second; printf(" %d\n",tot);
}
