// Any finite abelian group given by cyclic factors (order<=28): checks oddness claim and whether
// A={x in S:-x notin S} is a coset of a subgroup H with S+H=S.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
typedef uint32_t u;
int main(int c,char**v){std::vector<int>m;int n=1;for(int i=1;i<c;i++){m.push_back(atoi(v[i]));n*=m.back();}
 std::vector<std::vector<int>>ad(n,std::vector<int>(n));std::vector<int>ng(n);
 auto dec=[&](int x){std::vector<int>r;for(int q:m){r.push_back(x%q);x/=q;}return r;};
 auto enc=[&](std::vector<int>r){int x=0;for(int i=m.size()-1;i>=0;i--)x=x*m[i]+r[i];return x;};
 for(int i=0;i<n;i++){auto a=dec(i);auto z=a;for(size_t k=0;k<m.size();k++)z[k]=(m[k]-a[k])%m[k];ng[i]=enc(z);
  for(int j=0;j<n;j++){auto b=dec(j);for(size_t k=0;k<m.size();k++)b[k]=(a[k]+b[k])%m[k];ad[i][j]=enc(b);}}
 long sol=0,as=0,asodd=0,notcoset=0,notper=0,zero=0,ex=0;
 std::vector<int>in(n);
 for(u S=1;S<(1u<<n);S++){bool ok=true;for(u r=S;r&&ok;r&=r-1){int x=__builtin_ctz(r);for(u q=S;q;q&=q-1){int y=__builtin_ctz(q);
   if(!(S>>ad[x][y]&1)&&!(S>>ad[x][ng[y]]&1)){ok=false;break;}}}
  if(!ok)continue;sol++;u A=0;for(u r=S;r;r&=r-1){int x=__builtin_ctz(r);if(!(S>>ng[x]&1))A|=1u<<x;}
  if(!A)continue;as++;if(__builtin_popcount(S)&1)asodd++; if(!(S&1))zero++;
  int a=__builtin_ctz(A);u H=0;for(u r=A;r;r&=r-1)H|=1u<<ad[__builtin_ctz(r)][ng[a]];
  bool sub=true,per=true;for(u r=H;r;r&=r-1){int h=__builtin_ctz(r);for(u q=H;q;q&=q-1)if(!(H>>ad[h][__builtin_ctz(q)]&1))sub=false;
   for(u q=S;q;q&=q-1)if(!(S>>ad[h][__builtin_ctz(q)]&1))per=false;}
  if(!sub)notcoset++;if(!per)notper++;
  if((!sub||!per)&&ex++<3){printf("  ex S:");for(u r=S;r;r&=r-1){auto z=dec(__builtin_ctz(r));printf(" ");for(int k:z)printf("%d",k);}puts("");}
 }
 printf("group");for(int q:m)printf(" %d",q);printf(": sol %ld asym %ld asymodd %ld asym-without-0 %ld notcoset %ld notperiodic %ld\n",sol,as,asodd,zero,notcoset,notper);
}
