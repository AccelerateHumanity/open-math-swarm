// N=6 data for the flag SDP with optimality conditions. args: classes6 classes5 outprefix
// every coefficient = average over all orderings p of the 6 (or 5) points.
// kinds: S (ordinary squares, blocks), D (second variation with weight ob), O (same, weight 1), Fd (degree mult. weight ob), F (weight 1); 5-point bracket: B_O, B_F
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct St{int n;int id[6][6][6];vector<array<int,3>>tr;St(int n):n(n){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int q=tr.size();tr.push_back({i,j,k});int a[3]={i,j,k};do id[a[0]][a[1]][a[2]]=q;while(next_permutation(a,a+3));}}};
int s[20];
u64 code(const St&S,const int*V,int k){u64 x=1;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){int q=S.id[V[i]][V[j]][V[l]];int d=s[q],r=0;if(d){int ap=S.tr[q][d-1];r=ap==V[i]?1:ap==V[j]?2:3;}x=x*4+r;}return x;}
map<pair<int,u64>,int> fl;map<int,int>nf;
int flag(int b,u64 x){auto p=make_pair(b,x);auto it=fl.find(p);if(it!=fl.end())return it->second;int i=nf[b]++;fl[p]=i;return i;}
map<u64,int>T4;int nb=2;
int main(int c,char**v){St S6(6),S5(5);string pre=v[3];
 FILE*o[4];const char*nm[4]={"S","D","O","X"};for(int i=0;i<4;i++)o[i]=fopen((pre+nm[i]).c_str(),"wb");
 typedef map<array<int,3>,int> MM;auto dump=[&](FILE*f,int g,MM&M){for(auto&e:M){int z[5]={g,e.first[0],e.first[1],e.first[2],e.second};fwrite(z,4,5,f);}};
 // D/O blocks: 100 = roots acute triple, 101 = roots obtuse at first; 102 = root one vertex with averaged flags. X: block 200, i=flag, j=0 (Fd) 1 (F)
 auto rooted4=[&](const St&S,const int*p){int A[4]={p[0],p[1],p[2],p[3]};u64 m=~0ull;sort(A+1,A+4);do m=min(m,code(S,A,4));while(next_permutation(A+1,A+4));return flag(200,m);};
 {ifstream f(v[1]);string ln;int g=0;while(getline(f,ln)){u64 k=stoull(ln);for(int t=0;t<20;t++)s[t]=(k>>(2*(19-t)))&3;
  MM M[4];int p[6]={0,1,2,3,4,5};
  auto add=[&](int w,int b,int i,int j){if(i>j)swap(i,j);M[w][{b,i,j}]++;};
  do{
   u64 ty=code(S6,p,4);{static unordered_map<u64,int> memo;int b;auto it=memo.find(ty);
     if(it==memo.end()){bool mn=1;int W[4],q[4]={0,1,2,3};do{for(int i=0;i<4;i++)W[i]=p[q[i]];if(code(S6,W,4)<ty){mn=0;break;}}while(next_permutation(q,q+4));b=-1;if(mn){b=nb++;T4[ty]=b;}memo[ty]=b;}else b=it->second;
     if(b>=0){int A[5]={p[0],p[1],p[2],p[3],p[4]},B[5]={p[0],p[1],p[2],p[3],p[5]};add(0,b,flag(b,code(S6,A,5)),flag(b,code(S6,B,5)));}}
   {int A[4]={p[0],p[1],p[2],p[3]},A2[4]={p[0],p[1],p[3],p[2]},B[4]={p[0],p[1],p[4],p[5]},B2[4]={p[0],p[1],p[5],p[4]};
     add(0,1,flag(1,min(code(S6,A,4),code(S6,A2,4))),flag(1,min(code(S6,B,4),code(S6,B2,4))));}
   add(0,0,s[S6.id[p[0]][p[1]][p[2]]]>0,s[S6.id[p[3]][p[4]][p[5]]]>0);nf[0]=2;
   u64 t3=code(S6,p,3);if(t3==4||t3==5){int bb=t3==4?100:101;int A[4]={p[0],p[1],p[2],p[3]},B[4]={p[0],p[1],p[2],p[4]};int i=flag(bb,code(S6,A,4)),j=flag(bb,code(S6,B,4));add(2,bb,i,j);if(s[S6.id[p[3]][p[4]][p[5]]])add(1,bb,i,j);}
   {int A[3]={p[0],p[1],p[2]},B[3]={p[0],p[3],p[4]};int i=flag(102,code(S6,A,3)),j=flag(102,code(S6,B,3));add(2,102,i,j);if(s[S6.id[p[1]][p[3]][p[5]]])add(1,102,i,j);}
   {int i=rooted4(S6,p);M[3][{200,i,1}]++;if(s[S6.id[p[0]][p[4]][p[5]]])M[3][{200,i,0}]++;}
  }while(next_permutation(p,p+6));
  for(int w=0;w<4;w++)dump(o[w],g,M[w]);g++;}printf("classes6 %d\n",g);}
 for(auto*f:o)fclose(f);
 FILE*b=fopen((pre+"B").c_str(),"wb");{ifstream f(v[2]);string ln;int g=0;while(getline(f,ln)){u64 k=stoull(ln);for(int t=0;t<10;t++)s[t]=(k>>(2*(9-t)))&3;MM M;int p[5]={0,1,2,3,4};
  do{auto add=[&](int b,int i,int j){if(i>j)swap(i,j);M[{b,i,j}]++;};u64 t3=code(S5,p,3);
   if(t3==4||t3==5){int bb=t3==4?100:101;int A[4]={p[0],p[1],p[2],p[3]},B[4]={p[0],p[1],p[2],p[4]};add(bb,flag(bb,code(S5,A,4)),flag(bb,code(S5,B,4)));}
   {int A[3]={p[0],p[1],p[2]},B[3]={p[0],p[3],p[4]};add(102,flag(102,code(S5,A,3)),flag(102,code(S5,B,3)));}
   M[{200,rooted4(S5,p),1}]++;}while(next_permutation(p,p+5));dump(b,g,M);g++;}printf("classes5 %d\n",g);}fclose(b);
 FILE*m=fopen((pre+"meta").c_str(),"w");for(auto&e:nf)fprintf(m,"%d %d\n",e.first,e.second);fclose(m);
 m=fopen((pre+"flags").c_str(),"w");for(auto&e:fl)fprintf(m,"%d %d %llu\n",e.first.first,e.second,e.first.second);for(auto&e:T4)fprintf(m,"T %d %llu\n",e.second,e.first);fclose(m);
}
