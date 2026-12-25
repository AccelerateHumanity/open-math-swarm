// for many potentials: # nonavoiding sigma with no strictly improving swap of two evens; # pi whose global minimisers include a bad one
#include <bits/stdc++.h>
using namespace std; int n,m;
bool avoids(const int*s){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
const int NP=22; const char*nm[NP]={"n12","len","min","max","area","logarea","sqrtlen","dx","inv-ish n12*100-inv","n12*100+inv","OO","OE","EE","OO*3+OE*2+EE","OO+2OE+3EE","OO+OE*2+EE","2OO+OE+2EE","logdx+logdy+1","n12+n21","vinc","n12^ dx>=3","sum1/len"};
void pot(const int*s,double*P){for(int i=0;i<NP;i++)P[i]=0;int inv=0;double c[3]={0,0,0};
 for(int i=0;i<n;i++){int mn=1e9,mx=-1;for(int j=i+1;j<n;j++){if(s[j]>s[i]){if(s[j]<mn){mn=s[j];int x=j-i,y=s[j]-s[i];P[0]++;P[1]+=x+y;P[2]+=min(x,y);P[3]+=max(x,y);P[4]+=x*y;P[5]+=log(x*y);P[6]+=sqrt(x+y);P[7]+=x;c[(s[i]%2==0)+(s[j]%2==0)]++;P[17]+=log(x*y)+1;P[20]+=x>=3&&y>=3;P[21]+=1.0/(x+y);}}
   else{inv++;if(s[j]>mx){mx=s[j];P[18]++;}}}}
 P[8]=P[0]*1000-inv;P[9]=P[0]*1000+inv;P[10]=c[0]*1000+P[0];P[11]=c[1]*1000+P[0];P[12]=c[2]*1000+P[0];P[13]=3*c[0]+2*c[1]+c[2];P[14]=c[0]+2*c[1]+3*c[2];P[15]=c[0]+2*c[1]+c[2];P[16]=2*c[0]+c[1]+2*c[2];P[18]+=P[0];
 // vincular 2-14-3 occurrences (a,d adjacent positions)
 for(int j=1;j+2<n;j++)if(s[j]<s[j+1])for(int i=0;i<j;i++)if(s[i]>s[j]&&s[i]<s[j+1])for(int l=j+2;l<n;l++)if(s[l]>s[i]&&s[l]<s[j+1])P[19]++;}
int main(int a,char**v){m=atoi(v[1]);n=2*m-1;vector<int>p(m);iota(p.begin(),p.end(),1);int F=1;for(int i=2;i<m;i++)F*=i;
 vector<vector<int>>R;{vector<int>r(m-1);iota(r.begin(),r.end(),1);do R.push_back(r);while(next_permutation(r.begin(),r.end()));}
 map<vector<int>,int>id;for(int i=0;i<F;i++)id[R[i]]=i;vector<vector<int>>nb(F);for(int i=0;i<F;i++){auto q=R[i];for(int x=0;x<m-1;x++)for(int y=x+1;y<m-1;y++){swap(q[x],q[y]);nb[i].push_back(id[q]);swap(q[x],q[y]);}}
 vector<array<double,NP>>V(F);vector<char>ok(F);long tot=0,N=0;long loc[NP]={},ga[NP]={},gs[NP]={};
 do{N++;for(int i=0;i<F;i++){int s[40];for(int k=0;k<m;k++){s[2*k]=2*p[k]-1;if(k<m-1)s[2*k+1]=2*R[i][k];}ok[i]=avoids(s);pot(s,V[i].data());tot+=!ok[i];}
  for(int q=0;q<NP;q++){double b=1e18;for(int i=0;i<F;i++)b=min(b,V[i][q]);bool A=1,S=0;for(int i=0;i<F;i++){if(V[i][q]<b+1e-9){A&=ok[i];S|=ok[i];}if(!ok[i]){bool im=0;for(int j:nb[i])if(V[j][q]<V[i][q]-1e-9){im=1;break;}loc[q]+=!im;}}ga[q]+=!A;gs[q]+=!S;}
 }while(next_permutation(p.begin(),p.end()));
 printf("m=%d pis=%ld bad sigma=%ld\n",m,N,tot);for(int q=0;q<NP;q++)printf("  %-22s stuck=%ld  pi with a bad minimiser=%ld  all minimisers bad=%ld\n",nm[q],loc[q],ga[q],gs[q]);}
