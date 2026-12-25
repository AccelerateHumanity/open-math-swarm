// Exhaustive check of Conjecture 4.5 (arXiv:2609.10148) for given p:
// all B containing 0,1 (normalised by common affine map), all A with |A|=k, l>=3, k>=l+3, k+l<=p,
// |A^+B|=k+l-2  =>  |A+B| in {k+l-1, p}. A is found by DFS over a bitmask with pruning on |A^+B|.
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned long long u;
int p; u full; long long cnt[64][64][3];
u rot(u x,int s){s%=p; return ((x<<s)|(x>>(p-s)))&full;}
std::vector<int> Bv; int l;
u shB[64]; // for element a: set (a+B)\{2a}
void dfs(int start,int k,u Aset,u rs,u os,int maxk){
  // rs = restricted sumset so far; must stay <= maxk+l-2 at end: prune using |rs| <= maxk+l-2
  if(k>=l+3 && k+l<=p && __builtin_popcountll(rs)==k+l-2){
    int s=__builtin_popcountll(os); int c= s==k+l-1?0:(s==p?1:2);
    cnt[k][l][c]++;
    if(c==2){printf("COUNTEREXAMPLE p=%d A=%llx B=",p,Aset);for(int b:Bv)printf("%d ",b);printf("\n");}
  }
  if(k==maxk) return;
  for(int a=start;a<p;a++){
    u nr=rs|shB[a]; int nk=k+1;
    if(__builtin_popcountll(nr)>maxk+l-2) continue;
    u no=os|rot(0,0); // placeholder
    u ob=0; for(int b:Bv) ob|=1ULL<<((a+b)%p);
    dfs(a+1,nk,Aset|(1ULL<<a),nr,os|ob,maxk);
  }
}
int main(int c,char**v){p=atoi(v[1]); int lmax=c>2?atoi(v[2]):p; full=(p==64)?~0ULL:((1ULL<<p)-1);
 for(l=3;l<=lmax && 2*l+3<=p;l++){
  // enumerate B ⊇{0,1}, |B|=l
  std::vector<int> idx(l-2); for(int i=0;i<l-2;i++)idx[i]=i+2;
  while(1){
    Bv.assign({0,1}); for(int x:idx)Bv.push_back(x);
    for(int a=0;a<p;a++){u s=0;for(int b:Bv) if(b!=a) s|=1ULL<<((a+b)%p); shB[a]=s;}
    dfs(0,0,0,0,0,p-l);
    int i=l-3; while(i>=0 && idx[i]==p-(l-2)+i) i--; if(i<0)break; idx[i]++; for(int j=i+1;j<l-2;j++)idx[j]=idx[j-1]+1;
  }
  for(int k=l+3;k+l<=p;k++) printf("p=%d k=%d l=%d  AP-type(|A+B|=k+l-1):%lld full:%lld other:%lld\n",p,k,l,cnt[k][l][0],cnt[k][l][1],cnt[k][l][2]);
  fflush(stdout);
 }
}
