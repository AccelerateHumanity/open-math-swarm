// Regularity of Q^n + (f^k) in R = F_p[x,y,a,b], Q=(x^3,y^3), f = a x y - b (x^2+y^2).
// Method: R/(Q^n+f^k) = (+)_t M_t(-t), M_t = coker( T(-k) (x) k[x,y]_{t-2k} --f^k--> T (x) (A_n)_t ),
// A_n = k[x,y]/Q^n, T = k[a,b].  reg_R = max_t (t + reg_T M_t)  (cf. arXiv 2612.09107, (2.1)-(2.2)).
// The kernel of the presentation is free over T; its generator degrees equal the minimal
// (Kronecker) indices of the dehomogenized matrix over k[a] (b=1), computed here by the
// Mulders-Storjohann weak Popov algorithm on [I | Phi^T] with a huge shift on the Phi^T part.
// reg_T M_t = max(0 [M_t != 0], k-1 [source nonzero], k+d-2 [kernel generators of coefficient degree d>=1]).
// Output: reg of the ideal = 1 + reg of quotient.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int P;
typedef vector<int> poly; // coefficients mod P, trimmed (empty = 0)
static inline int md(ll v){v%=P; if(v<0)v+=P; return (int)v;}
int inv(int a){int r=1,e=P-2; ll b=a; while(e){if(e&1)r=(ll)r*b%P; b=b*b%P; e>>=1;} return r;}
void trim(poly&p){while(!p.empty()&&p.back()==0)p.pop_back();}
int deg(const poly&p){return (int)p.size()-1;}
poly mul(const poly&a,const poly&b){ if(a.empty()||b.empty())return {}; poly c(a.size()+b.size()-1,0);
  for(size_t i=0;i<a.size();i++) if(a[i]) for(size_t j=0;j<b.size();j++) c[i+j]=(c[i+j]+(ll)a[i]*b[j])%P; trim(c); return c;}
// p -= c * u^e * q
void submul(poly&p,const poly&q,int c,int e){ if(q.empty())return; if((int)p.size()<(int)q.size()+e) p.resize(q.size()+e,0);
  for(size_t j=0;j<q.size();j++) if(q[j]) p[j+e]=md(p[j+e]-(ll)c*q[j]); trim(p);}

// returns list of kernel minimal indices of matrix Phi (rows x cols), kernel = {v : Phi v = 0}
vector<int> kernelDegrees(const vector<vector<poly>>&Phi,int rows,int cols){
  // build cols x (cols+rows) matrix: [I | Phi^T]; shift H on Phi^T part (positions cols..cols+rows-1)
  const int H=1<<24; int W=cols+rows;
  vector<vector<poly>> A(cols, vector<poly>(W));
  for(int i=0;i<cols;i++){A[i][i]={1}; for(int j=0;j<rows;j++) A[i][cols+j]=Phi[j][i];}
  auto sd=[&](int i,int j){int d=deg(A[i][j]); if(d<0) return INT_MIN; return d+(j>=cols?H:0);};
  auto LP=[&](int i,int &D){int best=INT_MIN,pos=-1; for(int j=0;j<W;j++){int s=sd(i,j); if(s>=best && s!=INT_MIN){best=s;pos=j;}} D=best; return pos;};
  vector<int> lp(cols), D(cols);
  for(int i=0;i<cols;i++) lp[i]=LP(i,D[i]);
  while(true){
    map<int,int> seen; bool changed=false;
    for(int i=0;i<cols && !changed;i++){ if(lp[i]<0) continue;
      auto it=seen.find(lp[i]);
      if(it==seen.end()){seen[lp[i]]=i; continue;}
      int i2=it->second; int a=i, b=i2; if(D[a]<D[b]) swap(a,b); // reduce a by b
      int j=lp[a]; int e=D[a]-D[b]; int c=(ll)A[a][j].back()*inv(A[b][j].back())%P;
      for(int jj=0;jj<W;jj++) submul(A[a][jj],A[b][jj],c,e);
      lp[a]=LP(a,D[a]); changed=true; }
    if(!changed) break;
  }
  vector<int> res;
  for(int i=0;i<cols;i++) if(lp[i]>=0 && lp[i]<cols) res.push_back(D[i]);
  sort(res.begin(),res.end()); return res;
}

int main(int argc,char**argv){
  P=atoi(argv[1]); int n=atoi(argv[2]); int k1=atoi(argv[3]), k2=atoi(argv[4]); bool verbose=argc>5;
  for(int k=k1;k<=k2;k++){
    // coefficients of (a u - (u^2+1))^k as polys in a: c[j]
    vector<poly> c(1,poly{1});
    for(int s=0;s<k;s++){ vector<poly> nc(c.size()+2);
      for(size_t j=0;j<c.size();j++){ // times (-1) + a u + (-1) u^2
        poly t=c[j]; for(auto&v:t) v=md(-v); for(size_t q=0;q<t.size();q++) {if(nc[j].size()<t.size()) nc[j].resize(t.size(),0); nc[j][q]=md(nc[j][q]+t[q]);} trim(nc[j]);
        poly ta(c[j].size()+1,0); for(size_t q=0;q<c[j].size();q++) ta[q+1]=c[j][q]; trim(ta);
        if(nc[j+1].size()<ta.size()) nc[j+1].resize(ta.size(),0); for(size_t q=0;q<ta.size();q++) nc[j+1][q]=md(nc[j+1][q]+ta[q]); trim(nc[j+1]);
        if(nc[j+2].size()<t.size()) nc[j+2].resize(t.size(),0); for(size_t q=0;q<t.size();q++) nc[j+2][q]=md(nc[j+2][q]+t[q]); trim(nc[j+2]);
      } c=nc; }
    auto cj=[&](int j)->poly{ if(j<0||j>2*k) return {}; return c[j];};
    int best=-1, bestT=-1; vector<int> kd[2];
    for(int t=0;t<=3*n+1;t++){
      // target basis: monomials x^i y^{t-i} not in Q^n
      vector<int> tgt; for(int i=0;i<=t;i++) if(i/3+(t-i)/3<n) tgt.push_back(i);
      if(tgt.empty()) continue;
      int src=t-2*k; int regM=0;
      if(src>=0){ regM=max(regM,k-1);
        if(t>=3*n){ int cols=src+1, rows=tgt.size();
          vector<vector<poly>> Phi(rows, vector<poly>(cols));
          for(int r=0;r<rows;r++) for(int j=0;j<cols;j++) Phi[r][j]=cj(tgt[r]-j);
          vector<int> kdeg=kernelDegrees(Phi,rows,cols);
          for(int d:kdeg) if(d>=1) regM=max(regM,k+d-2);
          kd[t-3*n]=kdeg; } }
      if(t+regM>best){best=t+regM;bestT=t;}
    }
    int reg=best+1;
    printf("p=%d n=%d k=%d reg=%d (attained t=%d) reg-k=%d (reg-k)/n=%.4f",P,n,k,reg,bestT,reg-k,(double)(reg-k)/n);
    if(verbose){ for(int q=0;q<2;q++){printf(" | t=3n+%d kerdeg:",q); for(int d:kd[q]) printf(" %d",d);} }
    printf("\n"); fflush(stdout);
  }
}
