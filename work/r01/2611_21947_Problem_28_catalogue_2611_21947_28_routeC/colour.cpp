// "coloured" claim: points r^i_+- (i=1..n), thresholds beta_i (positive side), alpha_i (negative), alpha+beta=2,
// r^i_+ has i-coordinate beta_i*sig_i, r^i_- has -alpha_i*sig_i, sum 1/sig_i=1.  Choose ONE point per axis i (sign s),
// a sign pattern e, weights x>=0, sum x=1; phi = max min_i (e_i y_i/thr_i(e_i)). Minimise phi over data (adversarial random descent)
#include <bits/stdc++.h>
using namespace std; int n; mt19937_64 R; 
double U(){return uniform_real_distribution<double>(0,1)(R);} double N(){return normal_distribution<double>()(R);}
// value of matrix game A (rows i minimiser, columns j maximiser): enumerate square supports
bool solve(vector<vector<double>>M,vector<double>b,vector<double>&x){int k=b.size();for(int c=0;c<k;c++){int p=c;for(int r=c;r<k;r++)if(fabs(M[r][c])>fabs(M[p][c]))p=r;if(fabs(M[p][c])<1e-12)return 0;swap(M[p],M[c]);swap(b[p],b[c]);for(int r=0;r<k;r++)if(r!=c){double f=M[r][c]/M[c][c];for(int q=c;q<k;q++)M[r][q]-=f*M[c][q];b[r]-=f*b[c];}}x.resize(k);for(int c=0;c<k;c++)x[c]=b[c]/M[c][c];return 1;}
double game(const vector<vector<double>>&A){double best=-1e9;for(int J=1;J<(1<<n);J++)for(int I=1;I<(1<<n);I++){if(__builtin_popcount(I)!=__builtin_popcount(J))continue;int k=__builtin_popcount(I);vector<int>ii,jj;for(int t=0;t<n;t++){if(I>>t&1)ii.push_back(t);if(J>>t&1)jj.push_back(t);}
 vector<vector<double>>M(k+1,vector<double>(k+1));vector<double>b(k+1),x;for(int r=0;r<k;r++){for(int c=0;c<k;c++)M[r][c]=A[ii[r]][jj[c]];M[r][k]=-1;b[r]=0;}for(int c=0;c<k;c++)M[k][c]=1;M[k][k]=0;b[k]=1;
 if(!solve(M,b,x))continue;bool ok=1;for(int c=0;c<k;c++)if(x[c]<-1e-9)ok=0;if(!ok)continue;double v=1e9;for(int r=0;r<n;r++){double s=0;for(int c=0;c<k;c++)s+=A[r][jj[c]]*x[c];v=min(v,s);}best=max(best,v);}return best;}
int same; // same=1: require e=s
double phi(const vector<double>&p,bool bal){ // p: n sig-params, n centre params, 2*n*n off
 vector<double>tau(n),be(n),al(n);double S=0;for(int i=0;i<n;i++)S+=tau[i]=exp(p[i]);for(auto&t:tau)t/=S;for(int i=0;i<n;i++){be[i]=bal?1:2/(1+exp(p[n+i]));al[i]=2-be[i];}
 double best=-1e9;for(int s=0;s<(1<<n);s++)for(int e=0;e<(1<<n);e++){if(same&&e!=s)continue;vector<vector<double>>A(n,vector<double>(n));for(int j=0;j<n;j++){int m=s>>j&1;for(int i=0;i<n;i++){double y=i==j?(m?-al[j]:be[j]):p[2*n+2*(i*n+j)+m];y/=tau[j];A[i][j]=(e>>i&1)?-y/al[i]:y/be[i];}}best=max(best,game(A));}return best;}
int main(int c,char**a){n=atoi(a[1]);R.seed(atoi(a[2]));int runs=atoi(a[3]);bool bal=atoi(a[4]);same=atoi(a[5]);int it=atoi(a[6]);double gb=9;
 for(int r=0;r<runs;r++){vector<double>p(2*n+2*n*n);double sc=exp(N());for(auto&x:p)x=N()*sc;for(int i=0;i<2*n;i++)p[i]=N()*.7;double f=phi(p,bal),st=.5;for(int k=0;k<it;k++){auto q=p;if(U()<.5){for(auto&x:q)x+=N()*st;}else q[R()%q.size()]+=N()*st*3;double g=phi(q,bal);if(g<=f){if(g<f-1e-15)st=min(1.,st*1.5);p=q;f=g;}else st=max(1e-9,st*.97);}
  if(f<gb){gb=f;printf("%d %.9f :",r,f);for(double x:p)printf(" %.4f",x);puts("");fflush(stdout);}}
 printf("n=%d bal=%d same=%d min %.9f\n",n,bal,same,gb);}
