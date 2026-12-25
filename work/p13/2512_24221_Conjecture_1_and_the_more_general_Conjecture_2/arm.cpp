// Exact values of T(1^h,n,s): centre with n copies of H=T(s) and one arm of length h (h=0: T(n,s)).
#define NOMAIN
#include "types.cpp"
int main(int c,char**v){int N=atoi(v[1]),Hm=atoi(v[2]);U maxst=atoll(v[3]);
 int leaf=canon(0,0,0,{}),x=leaf;
 for(int i=c-1;i>=4;i--){int y=leaf;for(int j=0;j<atoi(v[i]);j++)y=add(y,x);x=y;}
 // closure of x
 set<int>S{x};vector<int>st{x};while(st.size()){int y=st.back();st.pop_back();for(auto&e:t[y].M)if(S.insert(e.second).second)st.push_back(e.second);}
 vector<int>ty(S.begin(),S.end());int L=ty.size();map<int,int>id;for(int i=0;i<L;i++)id[ty[i]]=i+1;
 static __int128 C[400][100];for(int i=0;i<400;i++){C[i][0]=1;for(int j=1;j<100;j++)C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
 while(N>1&&C[L+N][N]*(Hm+1)>maxst)N--;
 U tot=(U)C[L+N][N];int W=Hm+1;
 vector<int>P(Hm+3);P[0]=0;P[1]=1;for(int n=2;n<=Hm+1;n++){U s=1ull<<P[n-2];for(int i=1;i+1<n;i++)s|=1ull<<(P[i-1]^P[n-i-2]);P[n]=__builtin_ctzll(~s);}
 vector<vector<pair<int,int>>>mv(L+1);vector<int>G(L+1),p(L+1),q(L+1);
 for(int i=1;i<=L;i++){T&A=t[ty[i-1]];G[i]=A.g;p[i]=A.p;q[i]=A.q;for(auto&e:A.M)mv[i].push_back({id[e.second],e.first});for(int k=0;k<64;k++)if(A.V>>k&1)mv[i].push_back({0,k});sort(mv[i].rbegin(),mv[i].rend());}
 vector<unsigned char>f(tot*W);vector<int>a(N,0);
 auto R=[&](int i,int y)->U{return y?(U)C[y+N-1-i][N-i]:0;};
 vector<pair<U,int>>o;
 for(U r=0;r<tot;r++){int X=0,Y=0;for(int y:a)X^=G[y],Y^=p[y];U s0=0;o.clear();
  for(int i=0;i<N;i++){int y=a[i];if(!y)break;if(i+1<N&&a[i+1]==y)continue;s0|=1ull<<(X^G[y]^q[y]);
   U b=r-R(i,y);int j=i;for(auto&e:mv[y]){while(j+1<N&&a[j+1]>e.first){b=b-R(j+1,a[j+1])+R(j,a[j+1]);j++;}o.push_back({(b+R(j,e.first))*W,e.second});}}
  for(int h=0;h<W;h++){U s=1ull<<(Y^(h?P[h-1]:0));s|=sx(s0,P[h]);
   for(auto&e:o)s|=1ull<<(f[e.first+h]^e.second);
   if(h){s|=1ull<<(X^(h>1?P[h-2]:0));for(int pos=2;pos<=h;pos++)s|=1ull<<(f[r*W+pos-2]^(h>pos?P[h-pos-1]:0));}
   f[r*W+h]=__builtin_ctzll(~s);}
  int i=N-1;while(i>0&&a[i]==a[i-1])i--;a[i]++;for(int k=i+1;k<N;k++)a[k]=0;}
 // report: s, r, N, and all h whose last violation index n (g(n)!=g(n+2)) is late
 printf("s=");for(int i=4;i<c;i++)printf("%s ",v[i]);printf("types=%d N=%d ",L,N);
 int worst=0;string rep;
 for(int h=0;h<W;h++){vector<int>z;U q0=0;for(int n=1;n<=N;n++){q0+=R(n-1,L);z.push_back(f[q0*W+h]);}
  int last=0;for(int n=1;n+2<=N;n++)if(z[n-1]!=z[n+1])last=n;worst=max(worst,last);
  if(last>=N-4&&last>=3){rep+="\n   h="+to_string(h)+":";for(int e:z)rep+=" "+to_string(e);}}
 printf("worst last violation n=%d%s\n",worst,rep.c_str());}
