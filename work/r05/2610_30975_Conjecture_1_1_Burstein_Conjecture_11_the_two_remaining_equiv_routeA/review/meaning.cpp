// Literal transcription of the Lean definitions (0-based perms, iff-order-isomorphism) versus
// an independent transcription of the paper's (1-based word, standardisation of subsequences).
// Prints, for each n, the pairs of S4 patterns with equal Destop distribution (n<=NMAX).
#include <bits/stdc++.h>
using namespace std;
bool leanC(const vector<int>&s,const vector<int>&p){int n=p.size();
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){int f[4]={a,b,c,d};bool ok=true;
  for(int i=0;i<4&&ok;i++)for(int j=0;j<4;j++)if((s[i]<s[j])!=(p[f[i]]<p[f[j]])){ok=false;break;}
  if(ok)return true;}return false;}
int main(int argc,char**argv){int N=atoi(argv[1]);
 vector<vector<int>>pat;vector<int>q={1,2,3,4};do pat.push_back(q);while(next_permutation(q.begin(),q.end()));
 map<vector<int>,int>id;for(int i=0;i<24;i++)id[pat[i]]=i;
 vector<vector<char>>eq(24,vector<char>(24,1));
 for(int n=0;n<=N;n++){vector<int>p(n);iota(p.begin(),p.end(),0);
  vector<vector<long>>cnt(24,vector<long>(1<<(n+1),0));long mism=0;
  do{unsigned occ=0; // paper: standardise every 4-subsequence
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
    int v[4]={p[a]+1,p[b]+1,p[c]+1,p[d]+1};vector<int>st(4);for(int i=0;i<4;i++){st[i]=1;for(int j=0;j<4;j++)st[i]+=v[j]<v[i];}
    occ|=1u<<id[st];}
   int S=0;for(int i=1;i<n;i++)if(p[i-1]+1>p[i]+1)S|=1<<(p[i-1]+1);
   int SL=0;for(int i=0;i+1<n;i++)if(p[i+1]<p[i])SL|=1<<(p[i]+1);
   if(S!=SL)mism++;
   if(n<=7)for(int k=0;k<24;k++)if(leanC(pat[k],p)!=bool(occ>>k&1))mism++;
   for(int k=0;k<24;k++)if(!(occ>>k&1))cnt[k][S]++;
  }while(next_permutation(p.begin(),p.end()));
  for(int i=0;i<24;i++)for(int j=0;j<24;j++)if(cnt[i]!=cnt[j])eq[i][j]=0;
  long tot=0;for(long x:cnt[id[{2,3,1,4}]])tot+=x;
  printf("n=%d def-mismatches=%ld |Av(2314)|=%ld A:%d B:%d classes still together:",n,mism,tot,cnt[id[{2,3,1,4}]]==cnt[id[{3,1,2,4}]],cnt[id[{2,4,3,1}]]==cnt[id[{3,2,4,1}]]);
  vector<char>seen(24,0);for(int i=0;i<24;i++)if(!seen[i]){vector<int>c;for(int j=0;j<24;j++)if(eq[i][j]){c.push_back(j);seen[j]=1;}
   if(c.size()>1){printf(" {");for(int x:c){for(int y:pat[x])printf("%d",y);printf(" ");}printf("}");}}
  puts("");fflush(stdout);}
}
