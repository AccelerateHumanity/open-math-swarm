// Double coset posets as contingency tables. A table a (rows x cols = (r+1)x(c+1)) is changed to b by an
// integer r x c array D>=0 (difference of corner sums); order = componentwise order of D.
// entry_b(i,j) = a(i,j) - D(i,j) - D(i-1,j-1) + D(i-1,j) + D(i,j-1) >= 0.
// Random a, all D<=K; mu(0,D) for all D in the poset.  usage: grid r c K seconds seed cap
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U;
int r,c,K; size_t cap; int a[9][9]; int D[9][9]; vector<pair<int,U>> L; bool over; long nodes;
// cells are filled row by row; entry (i,j) (0-based) is decided once D(i,j) is set (D index shifted by 1)
void rec(int k,int sum,U x){ if(over)return; if(++nodes>4000000){over=true;return;}
  if(k==(r+1)*(c+1)){ if(L.size()>=cap){over=true;return;} L.push_back({sum,x});return;}
  int i=k/(c+1)+1,j=k%(c+1)+1; int base=a[i][j]-D[i-1][j-1]+D[i-1][j]+D[i][j-1];
  if(i==r+1||j==c+1){ D[i][j]=0; if(base>=0)rec(k+1,sum,x); return;}
  for(int d=0;d<=K&&d<=base;d++){D[i][j]=d;rec(k+1,sum+d,x|(U)d<<(4*((i-1)*c+j-1)));}
  D[i][j]=0;}
int main(int n,char**A){r=atoi(A[1]);c=atoi(A[2]);K=atoi(A[3]);double T=atof(A[4]);mt19937_64 R(atoi(A[5]));cap=atol(A[6]);
 const U H=0x8888888888888888ULL; map<int,long>h; long tests=0,ov=0; size_t mxs=0; time_t t0=time(0); set<int>seen;
 while(time(0)-t0<T){ double p0=(R()%1000)/1000.0,p1=(R()%1000)/1000.0; int mode=R()%2;
  for(int i=1;i<=r+1;i++)for(int j=1;j<=c+1;j++){double u=(R()%100000)/1e5; double q=p0; if(mode) q=p0*exp(-0.5*abs(i-j)) ;
    a[i][j]= u>q?0:((R()%1000)/1000.0<p1?1:2+R()%2);}
  L.clear();over=false;nodes=0;rec(0,0,0); if(over){ov++;continue;} if(L.size()<3)continue;
  sort(L.begin(),L.end()); size_t N=L.size();vector<int>m(N);tests++;mxs=max(mxs,N);
  for(size_t x=0;x<N;x++){int s=0;U X=L[x].second|H;for(size_t y=0;y<x;y++) s+= (((X-L[y].second)&H)==H)?m[y]:0; m[x]=x?-s:1; }
  for(size_t x=0;x<N;x++){h[m[x]]++; if(abs(m[x])>1&&seen.insert(m[x]).second){printf("FOUND mu=%d a=\n",m[x]);for(int i=1;i<=r+1;i++){for(int j=1;j<=c+1;j++)printf("%d ",a[i][j]);printf("\n");}printf("D=\n");for(int i=0;i<r;i++){for(int j=0;j<c;j++)printf("%d ",(int)(L[x].second>>(4*(i*c+j))&15));printf("\n");}fflush(stdout);} }
 }
 printf("%dx%d K%d tests %ld over %ld max %zu:",r,c,K,tests,ov,mxs);for(auto&k:h)printf(" [%d]=%ld",k.first,k.second);puts("");}
