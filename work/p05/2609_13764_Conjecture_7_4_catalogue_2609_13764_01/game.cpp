// online game: adversary gives odd values, we answer with even values; is there always an answer?
#include <bits/stdc++.h>
using namespace std; int m,n; int s[40]; long long nodes=0;
bool bad(int k,int c){ // appending c at position k creates a boxed 2143 ending there
  int H=1e9,Hp=-1; int L=-1,Lp=-1; // scan leftwards b
  for(int i=k-1;i>=0;i--){int x=s[i];
    if(x<c){ // candidate b: need no interior in (x,c)
      if(L<x){ if(L>=0&&Hp>=0&&Lp<Hp) return true; L=x;Lp=i;}
    } else if(x<H){H=x;Hp=i;}
  } return false;}
bool even(int k,unsigned long long used);
bool odd(int k,unsigned long long used){ nodes++;
  for(int c=1;c<=n;c+=2) if(!(used>>c&1)){ if(bad(k,c)) return false;}
  if(k==n-1) return true;
  for(int c=1;c<=n;c+=2) if(!(used>>c&1)){ s[k]=c; if(!even(k+1,used|1ull<<c)) return false;}
  return true;}
bool even(int k,unsigned long long used){
  for(int c=2;c<=n;c+=2) if(!(used>>c&1)&&!bad(k,c)){ s[k]=c; if(odd(k+1,used|1ull<<c)) return true;}
  return false;}
int main(int a,char**v){m=atoi(v[1]);n=2*m-1; bool r=odd(0,0);printf("m=%d online win=%d nodes=%lld\n",m,r,nodes);}
