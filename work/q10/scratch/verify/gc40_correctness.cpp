// independent check; A = vertices 0..a-1, B = a..a+b-1. usage: prog seed count
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937 R;
int pc(int x){return __builtin_popcount(x);}
struct Res{int f,p,minA,k;bool lam;vector<int> opt;};
bool conn(int n,const V&N){int s=1,o=0;while(s!=o){o=s;for(int i=0;i<n;i++)if(s>>i&1)s|=N[i];}return s==(1<<n)-1;}
int comps(int m,const V&N){int c=0;while(m){int s=m&-m,q=s;while(q){int v=__builtin_ctz(q);q&=q-1;int t=N[v]&m&~s;s|=t;q|=t;}m&=~s;c++;}return c;}
Res solve(int a,int b,const V&N){int n=a+b,F=1<<n;Res r;r.f=0;
 vector<int> e(F,0),en(F,0);vector<signed char> d(F,99);
 for(int m=1;m<F;m++){int v=__builtin_ctz(m);e[m]=e[m&(m-1)]+pc(N[v]&m);
  if(pc(m)>r.f && e[m]<pc(m) && e[m]==pc(m)-comps(m,N))r.f=pc(m);}
 for(int i=0;i<n;i++)en[1<<i]=1<<i;
 for(int m=1;m<F;m++)for(int q=en[m];q;q&=q-1){int v=__builtin_ctz(q);for(int t=N[v]&~m;t;t&=t-1){int w=t&-t;en[m|w]|=w;}}
 d[0]=0;for(int m=1;m<F;m++){int l=m&-m,rest=m^l;for(int s=rest;;s=(s-1)&rest){if(en[s|l])d[m]=min<int>(d[m],d[rest^s]+1);if(!s)break;}}
 r.p=d[F-1];int A=(1<<a)-1;r.minA=99;for(int s=0;s<(1<<b);s++)r.minA=min<int>(r.minA,d[A|s<<a]);
 r.k=-99;V def(1<<a),L(1<<a);for(int S=0;S<=A;S++){int l=0;for(int y=a;y<n;y++)l+=pc(N[y]&S)>=2;L[S]=l;def[S]=pc(S)-l;r.k=max(r.k,def[S]);}
 r.lam=false;for(int S=0;S<=A;S++)if(def[S]==r.k){r.opt.push_back(S);r.lam|=L[S]>0;}
 return r;}
map<string,long> C;
void req(bool c,const char*w,int a,int b,const V&N){C[w]++;if(!c){printf("FAIL %s a=%d b=%d:",w,a,b);for(int y=a;y<a+b;y++)printf(" %d",N[y]);puts("");exit(1);}}
void test(int a,const V&B){int b=B.size(),n=a+b;V N(n,0);for(int j=0;j<b;j++)for(int i=0;i<a;i++)if(B[j]>>i&1){N[i]|=1<<(a+j);N[a+j]|=1<<i;}
 if(!conn(n,N))return;Res r=solve(a,b,N);int l=n-r.p,t=n-r.f,D=0;for(int x:N)D=max(D,pc(x));
 req(r.f>=b+r.k,"L1",a,b,N);if(r.lam)req(r.f>=b+r.k+1,"L1+",a,b,N);
 req(r.minA<=r.k,D<=3?"LV deg<=3":"LV a<=7",a,b,N);
 req(l>=2*(a-r.minA),"edges",a,b,N);req(l>=2*t,"T2/T4",a,b,N);
 if((n+r.p)%2||r.lam||r.minA<r.k||r.k==1)req(l>=2*t+1,"T2abc/P3",a,b,N);
 req(l>=2*t+1,"C40",a,b,N);
 if(!r.lam)for(int y=0;y<b;y++){bool all=true;for(int S:r.opt)all&=(S&B[y])!=0;if(all){req(l>=2*(a-r.k)+1,"T2e",a,b,N);break;}}
 if(r.k>=2&&!r.lam&&(n+r.p)%2==0&&r.f==b+r.k)C["(open class)"]++;
}
void rec(int a,int b,int from,V&B){if((int)B.size()==b){test(a,B);return;}for(int m=from;m<(1<<a);m++){B.push_back(m);rec(a,b,m,B);B.pop_back();}}
int main(int c,char**v){R.seed(atoi(v[1]));int M=atoi(v[2]);V B;
 for(int a=1;a<=3;a++)for(int b=1;b<=7;b++)rec(a,b,1,B);for(int b=1;b<=5;b++)rec(4,b,1,B);
 puts("exhaustive done");for(auto&x:C)printf("%s: %ld\n",x.first.c_str(),x.second);fflush(stdout);C.clear();
 for(int i=0;i<M;i++){int n=9+R()%5,a=3+R()%5,b=n-a;if(b<1)continue;V N(n,0);B.assign(b,0);V da(a,0);bool lo=i%2;double q=.2+.1*(R()%6);
  // random spanning-ish then edges, with degree cap 3 for odd i
  auto add=[&](int x,int y){if(B[y]>>x&1)return;if(lo&&(da[x]>=3||pc(B[y])>=3))return;B[y]|=1<<x;da[x]++;};
  if(lo){for(int s=0;s<4*n;s++)add(R()%a,R()%b);}else for(int y=0;y<b;y++)for(int x=0;x<a;x++)if(R()%1000<q*1000)add(x,y);
  test(a,B);}
 puts("random done");for(auto&x:C)printf("%s: %ld\n",x.first.c_str(),x.second);}
