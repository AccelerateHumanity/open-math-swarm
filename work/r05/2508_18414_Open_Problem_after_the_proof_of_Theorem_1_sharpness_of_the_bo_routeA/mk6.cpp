// N=6 flag matrices. types: sizes 4 (flags on 5) , 2 (flags on 4), 0 (flags on 3). 6-point classes from file.
// output: binary lines "g block i j coef" (i<=j) ; coef = number of (ordered embedding, split) counts symmetrized
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int main(int c,char**v){ifstream f(v[1]);FILE*o=fopen(v[2],"wb");string ln;
 int id[6][6][6];vector<array<int,3>>tr;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){int q=tr.size();tr.push_back({i,j,k});int a[3]={i,j,k};do id[a[0]][a[1]][a[2]]=q;while(next_permutation(a,a+3));}
 map<u64,int> T4; // canonical ordered type code -> block (canonical representative = min over perms)
 map<pair<int,u64>,int> fl;map<int,int>nf;int nb=2; // block0: empty type, block1: size-2 type
 int s[20];
 auto code=[&](const int*V,int k){u64 x=1;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){int q=id[V[i]][V[j]][V[l]];int d=s[q];int r=0;if(d){int ap=tr[q][d-1];r=ap==V[i]?1:ap==V[j]?2:3;}x=x*4+r;}return x;};
 auto flag=[&](int b,u64 x){auto p=make_pair(b,x);auto it=fl.find(p);if(it!=fl.end())return it->second;int i=nf[b]++;fl[p]=i;return i;};
 int g=0;while(getline(f,ln)){u64 k=stoull(ln);for(int t=0;t<20;t++)s[t]=(k>>(2*(19-t)))&3;
  map<array<int,3>,int>M;int cls=0;for(int t=0;t<20;t++)cls+=s[t]>0;
  int p[6]={0,1,2,3,4,5};
  auto add=[&](int b,int i,int j){if(i>j)swap(i,j);M[{b,i,j}]++;};
  do{ // full ordered; restrict redundant orders
   if(p[4]<p[5]){ // size4: roots p0..p3
     u64 ty=code(p,4);bool mn=1;int W[4];int q[4]={0,1,2,3};do{for(int i=0;i<4;i++)W[i]=p[q[i]];if(code(W,4)<ty){mn=0;break;}}while(next_permutation(q,q+4));
     if(mn){auto it=T4.find(ty);int b;if(it==T4.end()){b=nb++;T4[ty]=b;}else b=it->second;
      int A[5]={p[0],p[1],p[2],p[3],p[4]},B[5]={p[0],p[1],p[2],p[3],p[5]};add(b,flag(b,code(A,5)),flag(b,code(B,5)));}}
   if(p[2]<p[3]&&p[4]<p[5]){int A[4]={p[0],p[1],p[2],p[3]},A2[4]={p[0],p[1],p[3],p[2]},B[4]={p[0],p[1],p[4],p[5]},B2[4]={p[0],p[1],p[5],p[4]};
     add(1,flag(1,min(code(A,4),code(A2,4))),flag(1,min(code(B,4),code(B2,4))));}
   if(p[0]<p[1]&&p[1]<p[2]&&p[3]<p[4]&&p[4]<p[5]){int a=s[id[p[0]][p[1]][p[2]]]>0,b=s[id[p[3]][p[4]][p[5]]]>0;add(0,a,b);nf[0]=2;}
  }while(next_permutation(p,p+6));
  int h[3]={-1,g,cls};fwrite(h,4,3,o); int cnt=M.size();fwrite(&cnt,4,1,o);
  for(auto&e:M){int z[4]={e.first[0],e.first[1],e.first[2],e.second};fwrite(z,4,4,o);} g++;}
 fclose(o);printf("classes %d blocks %d:",g,nb);for(int b=0;b<nb;b++)printf(" %d",nf[b]);puts("");}
