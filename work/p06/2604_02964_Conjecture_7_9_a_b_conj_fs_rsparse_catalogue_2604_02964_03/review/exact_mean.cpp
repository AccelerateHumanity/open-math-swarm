// E[FS(u,v)] for larger n from the record-set counts prod C_gap (Prop. 8.1), with the literal
// index range i<=1+max(FS(u),FS(v)): sum over m = max(FS(u),FS(v)) = last position not a common record.
#include <bits/stdc++.h>
using namespace std; typedef double d;
int main(int c,char**v){for(int k=1;k<c;k++){int n=atoi(v[k]),M=n+2;vector<d>p(n+2);p[0]=.25;
 for(int g=0;g<=n;g++)p[g+1]=p[g]*2*(2*g+1)/(g+2.)/4;
 auto id=[&](int g,int h,int D){return ((size_t)g*M+h)*M+D;};
 // state at i: g,h = nonrecords waiting for a record to the left; D = max_{k>i}Y_k - Y_{i+1}
 // w=weight, y=weighted sum of nonrecords so far (both permutations)
 vector<d> w((size_t)M*M*M),y(w.size()),w2,y2;d tw=0,ty=0;
 for(int i=n;i>=1;i--){w2.assign(w.size(),0);y2=w2;
  auto step=[&](int g,int h,int D,d W,d Y,d off,bool start){
   for(int a=0;a<2;a++)for(int b=0;b<2;b++){if(i==1&&(a||b))continue;if(start&&!a&&!b)continue;
    d f=(a?1:p[g])*(b?1:p[h]);int E=max(0,D+1-a-b);size_t t=id(a?g+1:0,b?h+1:0,E);
    w2[t]+=W*f;y2[t]+=(Y+off+(W*(a+b)))*f;}};
  int s=n-i;for(int g=0;g<=s;g++)for(int h=0;h<=s;h++)for(int D=0;D<=s;D++){size_t t=id(g,h,D);if(w[t])step(g,h,D,w[t],y[t],0,false);}
  // new pairs with m=i>=2: positions i+1..n are common records with gap 0, weight p0^2 each
  if(i>=2)step(0,0,0,pow(p[0],2.*(n-i)),0,0,true);
  w.swap(w2);y.swap(y2);}
 for(int D=0;D<=n;D++){size_t t=id(0,0,D);tw+=w[t];ty+=y[t]+D*w[t];}
 d idw=pow(p[0],2.*n);tw+=idw;ty+=idw; // u=v=id: FS=1
 // normalisation check: tw = (C_n/4^n)^2
 d C=1;for(int j=0;j<n;j++)C*=2*(2*j+1)/(j+2.)/4;
 d e=ty/tw-2*n;printf("n=%d weight ratio %.12f  E[FS]-2n=%.9f  E+6n/(n+2)-6=%.9f\n",n,tw/(C*C),e,e+6.*n/(n+2)-6);fflush(stdout);}}
