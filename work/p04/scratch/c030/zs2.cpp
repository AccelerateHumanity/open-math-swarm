// w_2(n): longest sequence over (Z/n^2)^2 \ nG with no subset sum in nG\{0}
#include <bits/stdc++.h>
using namespace std;
int n,m,G; vector<int> R; int best=0; vector<int> cur,bestv;
typedef bitset<1296> B; // up to n=6
vector<int> addt[1296]; // not used
B badmask;
int add(int a,int b){int a1=a/m,a2=a%m,b1=b/m,b2=b%m; return ((a1+b1)%m)*m+(a2+b2)%m;}
vector<vector<int>> perm; // perm[x][s]= s+x
B shift(const B&S,int x){ B T; for(int s=S._Find_first(); s<G; s=S._Find_next(s)) T[perm[x][s]]=1; return T;}
long long nodes=0;
void dfs(int start,const B&S){
  nodes++;
  if((int)cur.size()>best){best=cur.size(); bestv=cur; printf("len %d:",best); for(int x:cur)printf(" (%d,%d)",x/m,x%m); puts(""); fflush(stdout);}
  for(int i=start;i<(int)R.size();i++){ int x=R[i];
    B T=shift(S,x); if((T&badmask).any()) continue;
    cur.push_back(x); dfs(i,S|T); cur.pop_back();}
}
int main(int argc,char**argv){ n=atoi(argv[1]); m=n*n; G=m*m;
  perm.assign(G,vector<int>(G)); for(int x=0;x<G;x++)for(int s=0;s<G;s++)perm[x][s]=add(s,x);
  for(int x=0;x<G;x++){int a=x/m,b=x%m; if(a%n==0&&b%n==0){ if(x) badmask[x]=1;} else R.push_back(x);}
  // WLOG first element (1,0) (GL2 transitive on non-nG elements); then rest any multiset
  B S; S[0]=1; int x0=1*m+0; B T=shift(S,x0); cur.push_back(x0); S|=T;
  dfs(0,S); printf("n=%d best=%d (conj max 4n-4=%d) nodes=%lld\n",n,best,4*n-4,nodes);}
