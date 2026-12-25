// Local-search upper bound for d(K, simplex) = min over simplices T=conv(v_0..v_n) in K of
// 1 + sum_i max_{w in vert K} ( -lambda_i(w) ).  Sequential LP, many starts.
#include <bits/stdc++.h>
using namespace std; typedef double D;
struct LP{ // min sum c x, x>=0, A x>=b, c>=0 ; solved through dual (max b y, A^T y<=c)
  int n,m; vector<D> T; vector<int> bas; // rows n, cols m+n+1
  D& a(int i,int j){return T[i*(m+n+1)+j];}
  bool solve(const vector<vector<D>>&A,const vector<D>&b,const vector<D>&c,vector<D>&x,vector<D>*y=0){
    m=A.size();n=c.size();int W=m+n+1;T.assign((n+1)*W,0);bas.resize(n);
    for(int i=0;i<n;i++){for(int j=0;j<m;j++)a(i,j)=A[j][i];a(i,m+i)=1;a(i,m+n)=c[i]+1e-10*(1+((i*7919)%101)/101.);bas[i]=m+i;}
    for(int j=0;j<m;j++)a(n,j)=-b[j];
    for(int it=0;it<3000;it++){int e=-1;D best=-1e-10;
      if(it<1500){for(int j=0;j<W-1;j++)if(a(n,j)<best){best=a(n,j);e=j;}}
      else for(int j=0;j<W-1;j++)if(a(n,j)<-1e-10){e=j;break;}
      if(e<0){x.resize(n);for(int i=0;i<n;i++)x[i]=a(n,m+i);
        if(y){y->assign(m,0);for(int i=0;i<n;i++)if(bas[i]<m)(*y)[bas[i]]=a(i,m+n);}return true;}
      int l=-1;D br=1e300;for(int i=0;i<n;i++)if(a(i,e)>1e-10){D r=a(i,m+n)/a(i,e);if(r<br-1e-15||(r<br+1e-15&&a(i,e)>a(l,e))){br=r;l=i;}}
      if(l<0)return false;
      D p=1/a(l,e);D*R=&T[l*W];for(int j=0;j<W;j++)R[j]*=p;
      for(int i=0;i<=n;i++)if(i!=l){D q=a(i,e);if(q!=0){D*S=&T[i*W];for(int j=0;j<W;j++)S[j]-=q*R[j];}}
      bas[l]=e;}
    return false;}
};
struct Body{int n;vector<vector<D>>w,f;}; // f: normal, offset  f.x<=off
static bool inv(vector<vector<D>>M,vector<vector<D>>&R){int n=M.size();R.assign(n,vector<D>(n,0));for(int i=0;i<n;i++)R[i][i]=1;
  for(int c=0;c<n;c++){int p=c;for(int i=c;i<n;i++)if(fabs(M[i][c])>fabs(M[p][c]))p=i;if(fabs(M[p][c])<1e-9)return false;swap(M[p],M[c]);swap(R[p],R[c]);
    D q=1/M[c][c];for(int j=0;j<n;j++){M[c][j]*=q;R[c][j]*=q;}for(int i=0;i<n;i++)if(i!=c){D z=M[i][c];if(z)for(int j=0;j<n;j++){M[i][j]-=z*M[c][j];R[i][j]-=z*R[c][j];}}}return true;}
// L[i][k]=lambda_i(w_k)
static D eval(const Body&B,const vector<vector<D>>&v,vector<vector<D>>&R,vector<vector<D>>*L=0){int n=B.n;vector<vector<D>>M(n+1,vector<D>(n+1));
  for(int j=0;j<=n;j++){for(int c=0;c<n;c++)M[j][c]=v[j][c];M[j][n]=1;} if(!inv(M,R))return 1e9; // lambda(w)= (w,1) R
  D s=1;if(L)L->assign(n+1,vector<D>(B.w.size()));for(int i=0;i<=n;i++){D m=-1e300;for(size_t k=0;k<B.w.size();k++){D l=R[n][i];for(int c=0;c<n;c++)l+=B.w[k][c]*R[c][i];if(L)(*L)[i][k]=l;m=max(m,-l);}s+=m;}return s;}
static D slp(const Body&B,vector<vector<D>>&v,D stop){int n=B.n;vector<vector<D>>R,L;D cur=eval(B,v,R,&L);if(cur>1e8)return cur;D r=.3;LP lp;int nv=(n+1)*(n+1);
  for(int it=0;it<200&&r>1e-10;it++){vector<vector<D>>A;vector<D>b,c(nv,0),x;
    // x: eta_{j,c}+r (n(n+1)), t_i
    for(int i=0;i<=n;i++)c[n*(n+1)+i]=1;
    for(int i=0;i<=n;i++)for(size_t k=0;k<B.w.size();k++){vector<D>a(nv,0);D rhs=-L[i][k];
      for(int j=0;j<=n;j++)for(int q=0;q<n;q++){D g=R[q][i]*L[j][k];a[j*n+q]=-g;rhs-=g*r;}
      a[n*(n+1)+i]=1;A.push_back(a);b.push_back(rhs);}
    for(int j=0;j<=n;j++){for(auto&f:B.f){vector<D>a(nv,0);D s=-f[n];for(int q=0;q<n;q++){a[j*n+q]=-f[q];s+=f[q]*v[j][q]-f[q]*r;}A.push_back(a);b.push_back(s);}
      for(int q=0;q<n;q++){vector<D>a(nv,0);a[j*n+q]=-1;A.push_back(a);b.push_back(-2*r);}}
    if(!lp.solve(A,b,c,x)){r*=.5;continue;}
    D pred=1;for(int i=0;i<=n;i++)pred+=x[n*(n+1)+i];
    auto u=v;for(int j=0;j<=n;j++)for(int q=0;q<n;q++)u[j][q]+=x[j*n+q]-r;
    vector<vector<D>>R2,L2;D val=eval(B,u,R2,&L2);
    if(cur-pred<1e-11)break; 
    if(val<cur-1e-13){D rho=(cur-val)/(cur-pred);v=u;R=R2;L=L2;cur=val;if(rho>.7)r=min(1.,2*r);else if(rho<.25)r*=.5;}else r*=.3;
    if(stop>0&&r<1e-3&&cur>stop+.05)break;}
  return cur;}
extern "C" { // w: N*n, f: F*(n+1); out best v; returns best; hist gets all local values
 double dsimp(int n,int N,const double*w,int F,const double*f,int starts,unsigned seed,double*bestv,double*vals,double*allv){
  Body B;B.n=n;for(int k=0;k<N;k++)B.w.emplace_back(w+k*n,w+k*n+n);for(int k=0;k<F;k++)B.f.emplace_back(f+k*(n+1),f+k*(n+1)+n+1);
  mt19937 g(seed);uniform_real_distribution<D>U(0,1);D best=1e9;
  for(int s=0;s<starts;s++){vector<vector<D>>v(n+1,vector<D>(n,0)),R;D e;int tries=0;
    do{for(int j=0;j<=n;j++){vector<D>th(N);D z=0;D pw=(s%3==0)?1:(s%3==1?4:20);for(auto&t:th){t=pow(-log(U(g)+1e-300),pw);z+=t;}fill(v[j].begin(),v[j].end(),0);for(int k=0;k<N;k++)for(int q=0;q<n;q++)v[j][q]+=th[k]/z*B.w[k][q];}
      e=eval(B,v,R);}while(e>60&&tries++<200);
    D val=slp(B,v,allv?-1:best);if(vals)vals[s]=val;if(allv)for(int j=0;j<=n;j++)for(int q=0;q<n;q++)allv[(s*(n+1)+j)*n+q]=v[j][q];
    if(val<best){best=val;for(int j=0;j<=n;j++)for(int q=0;q<n;q++)bestv[j*n+q]=v[j][q];}}
  return best;}
}
