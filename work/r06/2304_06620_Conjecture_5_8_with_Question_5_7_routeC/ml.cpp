// Exhaustive check of the Main Lemma in Z/e: S closed (x,y in S => x+y in S or x-y in S), 0 in S,
// trivial stabiliser  =>  |S \ -S| <= 1.  Backtracking over elements in order 0,1,-1,2,-2,...
#include <bits/stdc++.h>
using namespace std;
int e; vector<int> ord_, pos; vector<int> st; long cnt=0, bad=0;
bool consistent(int v){ // v just decided; check all pairs with all three decided involving v
  for(int x=0;x<e;x++) if(st[x]==1) for(int y: {v}) {
    if(st[y]!=1) continue;
    int a[2][2]={{x,y},{y,x}};
    for(auto&p:a){int s=(p[0]+p[1])%e,d=(p[0]-p[1]+e)%e; if(st[s]==0&&st[d]==0) return false;}
  }
  // also pairs where v is the sum/difference and is 0
  if(st[v]==0) for(int x=0;x<e;x++) if(st[x]==1) for(int y=0;y<e;y++) if(st[y]==1){
    int s=(x+y)%e,d=(x-y+e)%e; if((s==v||d==v)&&st[s]==0&&st[d]==0) return false;}
  return true;
}
void rec(int k){
  if(k==e){ cnt++; vector<int>S; for(int i=0;i<e;i++) if(st[i]) S.push_back(i);
    for(int h=1;h<e;h++){bool ok=true; for(int s:S) if(!st[(s+h)%e]){ok=false;break;} if(ok) return;}
    int A=0; for(int s:S) if(!st[(e-s)%e]) A++;
    if(A>1){bad++; if(bad<5){printf("BAD e=%d:",e);for(int s:S)printf(" %d",s);puts("");}}
    return; }
  int v=ord_[k];
  for(int b=1;b>=0;b--){ st[v]=b; if(consistent(v)) rec(k+1); }
  st[v]=-1;
}
int main(int c,char**argv){ for(e=atoi(argv[1]);e<=atoi(argv[2]);e++){
  ord_.clear(); for(int i=0;i<=e/2;i++){ord_.push_back(i); if(i&&2*i!=e) ord_.push_back(e-i);}
  st.assign(e,-1); st[0]=1; cnt=bad=0; rec(1);
  printf("e=%d closed sets with 0: %ld, violations of Main Lemma: %ld\n",e,cnt,bad); fflush(stdout);} }
