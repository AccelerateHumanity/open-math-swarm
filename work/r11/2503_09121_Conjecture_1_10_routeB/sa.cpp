// SA over (A,B,F): minimise |(A+B)\F|-|A|-|B| s.t. |F∩(A+b)|<=D for b in B, |B|<=|A|
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
u s_[2];u rn(){u a=s_[0],b=s_[1];s_[0]=b;a^=a<<23;s_[1]=a^b^(a>>17)^(b>>26);return s_[1]+b;}double rd(){return (rn()>>11)*(1.0/9007199254740992.0);}
int main(int c,char**v){int D=atoi(v[1]),N=atoi(v[2]);double secs=atof(v[3]);u seed=atoi(v[4]);int fullB=c>5?atoi(v[5]):0;s_[0]=seed*7919+1;s_[1]=seed*104729+3;for(int i=0;i<50;i++)rn();
 int conj=-1-5*D/2; auto t0=chrono::steady_clock::now(); map<int,int> hist;int best=99;long runs=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){runs++;
  vector<char>A(N+1),B(N+1),F(2*N+1);vector<int>r(2*N+1,0),cn(N+1,0);int na=0,nb=0;
  int LB=N/2+rn()%(N/2+1);
  double pa=0.5+0.5*rd(),pb=0.5+0.5*rd();
  for(int i=0;i<=N;i++){A[i]=rd()<pa;B[i]=fullB?(i<=LB):(i<=LB&&rd()<pb);na+=A[i];nb+=B[i];}
  for(int i=0;i<=N;i++)if(A[i])for(int j=0;j<=N;j++)if(B[j])r[i+j]++;
  double lam=1.0+rd()*0.6,mu=1.0;
  auto pen=[&](int x){return x>D?x-D:0;};
  int S=0,P=0;for(int s=0;s<=2*N;s++)S+=r[s]>0;
  long IT=3000000;double T0=1.0,T1=0.12;
  auto en=[&](int S,int P,int na,int nb){return S-na-nb+lam*P+mu*max(0,nb-na);};
  double E=en(S,P,na,nb);int loc=99;
  for(long it=0;it<IT;it++){double T=T0*pow(T1/T0,(double)it/IT);
   // compose a move of 1 or 2 toggles
   int k=1+(rn()%3!=0);int ty[2],ix[2];
   for(int q=0;q<k;q++){int z=rn()%10;ty[q]=z<3?0:(z<5&&!fullB)?1:2;ix[q]=rn()%(ty[q]==2?2*N+1:N+1);}
   if(k==2&&rn()%2){ty[1]=ty[0];int lim=ty[0]==2?2*N:N;int st=1+rn()%4;ix[1]=ix[0]+(rn()%2?st:-st);if(ix[1]<0||ix[1]>lim)k=1;}
   auto tog=[&](int t,int i){
    if(t==0){int g=A[i]?-1:1;A[i]^=1;na+=g;for(int j=0;j<=N;j++){if(B[j]){int s=i+j;bool o=r[s]>0;r[s]+=g;bool n=r[s]>0;if(o!=n&&!F[s])S+=n?1:-1;}
      if(F[i+j]){if(B[j])P-=pen(cn[j]);cn[j]+=g;if(B[j])P+=pen(cn[j]);}}}
    else if(t==1){int g=B[i]?-1:1;B[i]^=1;nb+=g;P+=g*pen(cn[i]);for(int j=0;j<=N;j++)if(A[j]){int s=i+j;bool o=r[s]>0;r[s]+=g;bool n=r[s]>0;if(o!=n&&!F[s])S+=n?1:-1;}}
    else{int g=F[i]?-1:1;F[i]^=1;if(r[i]>0)S-=g;for(int b=max(0,i-N);b<=min(N,i);b++)if(A[i-b]){if(B[b])P-=pen(cn[b]);cn[b]+=g;if(B[b])P+=pen(cn[b]);}}};
   for(int q=0;q<k;q++)tog(ty[q],ix[q]);
   double E2=en(S,P,na,nb);
   if(E2<=E||rd()<exp((E-E2)/T)){E=E2;
     if(P==0&&nb<=na&&nb>0){int e=S-na-nb;if(e<loc)loc=e;if(e<best){best=e;printf("D %d N %d best %d (conj %d) A=",D,N,e,conj);for(int i=0;i<=N;i++)putchar(A[i]?'1':'0');printf(" B=");for(int i=0;i<=N;i++)putchar(B[i]?'1':'0');printf(" F=");for(int i=0;i<=2*N;i++)putchar(r[i]>0?(F[i]?'x':'o'):'.');puts(e<conj?" COUNTEREXAMPLE":"");fflush(stdout);if(e<conj)return 0;}}}
   else for(int q=k-1;q>=0;q--)tog(ty[q],ix[q]);
  }
  hist[loc]++;}
 printf("runs %ld:",runs);for(auto&p:hist)printf(" %d:%d",p.first,p.second);puts("");}
