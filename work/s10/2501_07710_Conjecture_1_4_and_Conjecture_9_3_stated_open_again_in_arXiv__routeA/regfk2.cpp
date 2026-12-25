// GF(2) bit-packed version of regfk.cpp (same method, same output format).
// reg(Q^n + (f^k)) over F_2, Q=(x^3,y^3), f = a x y + b (x^2+y^2), R = F_2[x,y,a,b].
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int NW; // words per polynomial
struct Mat { int rows, W; vector<u64> d; vector<int> dg; // dg = degree of entry, -1 if zero
  u64* e(int i,int j){return &d[((size_t)i*W+j)*NW];}
  int& D(int i,int j){return dg[(size_t)i*W+j];}
};
static int polydeg(const u64*p){for(int w=NW-1;w>=0;w--) if(p[w]) return w*64+63-__builtin_clzll(p[w]); return -1;}
// p ^= q << e
static void xorshift(u64*p,const u64*q,int qd,int e){ if(qd<0) return; if(qd+e>=NW*64){fprintf(stderr,"OVERFLOW\n"); exit(3);} int ws=e>>6, bs=e&63; int top=(qd>>6);
  if(bs==0){ for(int w=0;w<=top;w++) p[w+ws]^=q[w]; }
  else { for(int w=0;w<=top;w++){ p[w+ws]^=q[w]<<bs; if(w+ws+1<NW) p[w+ws+1]^=q[w]>>(64-bs);} } }

vector<int> kernelDegrees(const vector<vector<vector<int>>>&cpos /*unused*/, int rows,int cols, function<int(int,int,u64*)> fill){
  const int H=1<<24; int W=cols+rows; Mat A; A.rows=cols; A.W=W; A.d.assign((size_t)cols*W*NW,0); A.dg.assign((size_t)cols*W,-1);
  for(int i=0;i<cols;i++){ A.e(i,i)[0]=1; A.D(i,i)=0; for(int j=0;j<rows;j++){ A.D(i,cols+j)=fill(j,i,A.e(i,cols+j)); } }
  vector<int> lp(cols), SD(cols);
  auto LP=[&](int i){int best=INT_MIN,pos=-1; for(int j=0;j<W;j++){int d=A.D(i,j); if(d<0) continue; int s=d+(j>=cols?H:0); if(s>=best){best=s;pos=j;}} SD[i]=best; lp[i]=pos;};
  vector<int> owner(W,-1); vector<int> work;
  for(int i=0;i<cols;i++){LP(i); work.push_back(i);}
  while(!work.empty()){ int a=work.back(); work.pop_back();
    while(true){ if(lp[a]<0) break; int j=lp[a]; int b=owner[j];
      if(b<0||b==a){ owner[j]=a; break; }
      if(SD[a]<SD[b]) { owner[j]=a; swap(a,b); } // now reduce a (larger) by b (owner of j)
      int e=SD[a]-SD[b];
      for(int jj=0;jj<W;jj++){ int qd=A.D(b,jj); if(qd<0) continue; u64*p=A.e(a,jj); xorshift(p,A.e(b,jj),qd,e); A.D(a,jj)=polydeg(p);}
      LP(a);
    }
  }
  vector<int> res; for(int i=0;i<cols;i++) if(lp[i]>=0 && lp[i]<cols) res.push_back(SD[i]);
  sort(res.begin(),res.end()); return res;
}

int main(int argc,char**argv){
  int n=atoi(argv[1]); int k1=atoi(argv[2]), k2=atoi(argv[3]); int step=argc>4?atoi(argv[4]):1; bool verbose=argc>5;
  NW=(4*n+8*n/1+128)/64+1; // generous
  for(int k=k1;k<=k2;k+=step){
    // c[j] = coefficient of u^j in (a u + u^2 + 1)^k over F_2, as bit-polynomial in a
    int CW=(k+64)/64; vector<vector<u64>> c(2*k+1, vector<u64>(CW,0)); c[0][0]=1; int cur=0;
    for(int s=0;s<k;s++){ vector<vector<u64>> nc(2*k+1, vector<u64>(CW,0));
      for(int j=0;j<=cur;j++){ for(int w=0;w<CW;w++){ nc[j][w]^=c[j][w]; nc[j+2][w]^=c[j][w]; nc[j+1][w]^=(c[j][w]<<1); if(w+1<CW) nc[j+1][w+1]^=(c[j][w]>>63);} }
      c=nc; cur+=2; }
    auto fillc=[&](int j,u64*p)->int{ if(j<0||j>2*k) return -1; for(int w=0;w<CW;w++) p[w]=c[j][w]; return polydeg(p);} ;
    int best=-1,bestT=-1; vector<int> kd[2];
    for(int t=0;t<=3*n+1;t++){
      vector<int> tgt; for(int i=0;i<=t;i++) if(i/3+(t-i)/3<n) tgt.push_back(i);
      if(tgt.empty()) continue; int src=t-2*k; int regM=0;
      if(src>=0){ regM=max(regM,k-1);
        if(t>=3*n){ int cols=src+1, rows=tgt.size();
          auto fill=[&](int r,int jcol,u64*p)->int{ return fillc(tgt[r]-jcol,p);} ;
          vector<int> kdeg=kernelDegrees({},rows,cols,fill);
          for(int d:kdeg) if(d>=1) regM=max(regM,k+d-2);
          kd[t-3*n]=kdeg; } }
      if(t+regM>best){best=t+regM;bestT=t;}
    }
    int reg=best+1;
    printf("p=2 n=%d k=%d reg=%d (attained t=%d) reg-k=%d (reg-k)/n=%.4f",n,k,reg,bestT,reg-k,(double)(reg-k)/n);
    if(verbose){ for(int q=0;q<2;q++){printf(" | t=3n+%d kerdeg:",q); for(int d:kd[q]) printf(" %d",d);} }
    printf("\n"); fflush(stdout);
  }
}
