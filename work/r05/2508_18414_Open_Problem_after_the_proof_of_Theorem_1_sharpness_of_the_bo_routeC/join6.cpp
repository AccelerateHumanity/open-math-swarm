// joins the 5-point tables to 6-point patterns; digit of triple: 0 acute, 1+position of obtuse vertex
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int T6[20][3],T5[10][3],I6[6][6][6];
int main(){int c=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){T6[c][0]=i;T6[c][1]=j;T6[c][2]=k;I6[i][j][k]=c++;}
 c=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++){T5[c][0]=i;T5[c][1]=j;T5[c][2]=k;c++;}
 vector<array<int,20>> pt; vector<array<array<int,4>,20>> pd; int p[6]={0,1,2,3,4,5};
 do{array<int,20>a;array<array<int,4>,20>d;for(int t=0;t<20;t++){int q[3]={p[T6[t][0]],p[T6[t][1]],p[T6[t][2]]};int s[3]={q[0],q[1],q[2]};sort(s,s+3);a[t]=I6[s[0]][s[1]][s[2]];d[t][0]=0;for(int x=0;x<3;x++)d[t][1+x]=1+(find(s,s+3,q[x])-s);}pt.push_back(a);pd.push_back(d);}while(next_permutation(p,p+6));
 unordered_map<U,int> orb; orb.reserve(1<<24); int ncl=0; int K; cin>>K; FILE*f=fopen("/root/lab/tmp/leaves6.bin","wb");
 for(int o=0;o<K;o++){ vector<vector<array<unsigned char,128*1024>>> dummy;
  int tr[6][10]; vector<int> tb[6]; vector<vector<char>> pre[6];
  // order of triples: those without 5 first
  vector<int> ord; for(int t=0;t<20;t++)if(T6[t][2]!=5)ord.push_back(t); for(int t=0;t<20;t++)if(T6[t][2]==5)ord.push_back(t);
  int pos[20];for(int i=0;i<20;i++)pos[ord[i]]=i;
  // per subset: its triples sorted by ord position, prefix sets
  struct E{int nd;vector<vector<char>> has;int sh[20];} ; vector<vector<pair<int,int>>> chk(20); static vector<vector<vector<char>>> has; has.assign(6,{});
  int rk[6][20];memset(rk,-1,sizeof rk);
  for(int v=0;v<6;v++){int n;cin>>n;tb[v].resize(n);for(auto&x:tb[v])cin>>x;int S[5],k=0;for(int x=0;x<6;x++)if(x!=v)S[k++]=x;
   vector<int> idx(10);for(int a=0;a<10;a++)tr[v][a]=I6[S[T5[a][0]]][S[T5[a][1]]][S[T5[a][2]]],idx[a]=a;
   sort(idx.begin(),idx.end(),[&](int a,int b){return pos[tr[v][a]]<pos[tr[v][b]];});
   has[v].resize(11);for(int L=1;L<=10;L++)has[v][L].assign(1<<(2*L),0);
   for(int x:tb[v]){int code=0;for(int L=0;L<10;L++){code|=((x>>(2*idx[L]))&3)<<(2*L);has[v][L+1][code]=1;}}
   for(int L=0;L<10;L++)rk[v][tr[v][idx[L]]]=L;}
  long leaves=0; int code[21][6]={};
  function<void(int,U)> rec=[&](int i,U h){ if(i==20){leaves++; auto it=orb.find(h);int id; if(it!=orb.end())id=it->second; else{id=ncl++; for(size_t q=0;q<pt.size();q++){U g=0;for(int t=0;t<20;t++){int d=(h>>(2*t))&3;g|=(U)pd[q][t][d]<<(2*pt[q][t]);}orb.emplace(g,id);}} U r[2]={h,((U)o<<32)|(U)id};fwrite(r,8,2,f);return;}
   int t=ord[i];for(int d=0;d<4;d++){bool ok=true;for(int v=0;v<6&&ok;v++){code[i+1][v]=code[i][v];int L=rk[v][t];if(L>=0){code[i+1][v]|=d<<(2*L);if(!has[v][L+1][code[i+1][v]])ok=false;}} if(ok)rec(i+1,h|((U)d<<(2*t)));}};
  rec(0,0); printf("ot %d leaves %ld classes %d\n",o,leaves,ncl);fflush(stdout);
 } fclose(f);}
