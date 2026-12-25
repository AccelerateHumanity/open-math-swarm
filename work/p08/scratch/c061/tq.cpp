// three-quarters circulant digraphs: lattice test. usage: tq opt kmin kmax | tq ex kmax
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
// Z^2 / L with HNF: (x,y)->(x + h*q , y mod d) where index N=m*d, lattice gens (m,0),(h,d)
static vector<int> seen; static int st=0;
int covered(int m,int d,int h,int k,bool full){ // number of classes covered by ball radius k
  int N=m*d; if((int)seen.size()<N) seen.assign(N,0); st++; int c=0; int left=(3*k*k+5*k+2)/2;
  for(int r=k;r>=0;r--){ // outer shells first
    for(int q=0;q<3;q++) for(int i=0;i<=r;i++){ int x,y;
      if(q==0){x=i;y=r-i;} else if(q==1){ if(i==0||i==r+0&&0)continue; x=-i;y=r-i; if(y<0)continue;} else { if(i==0)continue; x=r-i;y=-i; if(r-i==0&&0)continue;}
      if(x<0&&y<0)continue; 
      ll t=y>=0? y/d : -((-y+d-1)/d); int yy=y-t*d; ll xx=(x-(ll)t*h)%m; if(xx<0)xx+=m; int id=xx+(ll)m*yy;
      left--; if(seen[id]!=st){seen[id]=st;c++;} }
    if(!full && c+left<N) return -1;
  } return c;}
int main(int a,char**v){ string s=v[1];
 if(s=="ex"){int K=atoi(v[2]); for(int k=2;k<=K;k+=2){ll q=k/4;ll N,b; if(k%4==0){N=18*q*q+11*q+1;b=18*q*q+5*q-1;}else{N=18*q*q+29*q+11;b=18*q*q+23*q+7;}
   int c1=covered(N,1,(((-b)%N)+N)%N,k,1),c2=covered(N,1,(((-b)%N)+N)%N,k-1,1); if(c1!=N||c2==N)printf("Conj2.3 existence fails k=%d %d %d N=%lld\n",k,c1,c2,N);}
  for(int k=1;k<=K;k++){ll N=(ll)k*k+4*k-2; ll h=(k+4)%N; int c1=covered(N,1,h,k,1),c2=covered(N,1,h,k-1,1); if(c1!=N||c2==N)printf("Conj2.4 fails k=%d N=%lld cov_k=%d cov_{k-1}=%d\n",k,N,c1,c2);} puts("ex done");}
 else {for(int k=atoi(v[2]);k<=atoi(v[3]);k+=2){int N0=(9*k*k+22*k+8)/8,M=(3*k*k+5*k+2)/2,best=0; string w; 
   for(int N=M;N>=N0-0;N--){bool f=0; for(int d=1;d<=N&&!f;d++)if(N%d==0){int m=N/d; for(int h=0;h<m;h++) if(covered(m,d,h,k,0)==N){f=1;w=to_string(N)+" m="+to_string(m)+" d="+to_string(d)+" h="+to_string(h);break;}} if(f){best=N;break;}}
   printf("k=%d N(k)=%d best=%d %s %s\n",k,N0,best,w.c_str(),best>N0?"COUNTEREXAMPLE":"");fflush(stdout);}}
}
