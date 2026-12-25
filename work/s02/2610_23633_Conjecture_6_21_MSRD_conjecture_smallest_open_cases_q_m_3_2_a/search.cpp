// Search for MSRD [(2,1^6),4]_{Q/q} systems in F_Q^4.
// Normal form: the six rank-one blocks are e1,e2,e3,e4,(1,1,1,1),w6 (they form a 6-arc).
// The rank-two block U=<P, lam R>_{F_q} spans a line l; MSRD <=> (i) W is a 6-arc,
// (ii) l is skew to the 15 secants of W, (iii) the q+1 points of L_U lie on none of the
// 20 planes spanned by 3 points of W.
#include <bits/stdc++.h>
using namespace std;
int p,e,Q,qs; vector<int> poly; // F_Q = F_p[x]/(poly), poly monic degree e, coeffs low..high
int ADD[64][64],MUL[64][64];
vector<int> digits(int a){vector<int> d(e);for(int i=0;i<e;i++){d[i]=a%p;a/=p;}return d;}
int undig(const vector<int>&d){int a=0;for(int i=e-1;i>=0;i--)a=a*p+d[i];return a;}
void build(){
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){auto x=digits(a),y=digits(b);vector<int> s(e);
    for(int i=0;i<e;i++)s[i]=(x[i]+y[i])%p;ADD[a][b]=undig(s);
    vector<int> pr(2*e,0);for(int i=0;i<e;i++)for(int j=0;j<e;j++)pr[i+j]=(pr[i+j]+x[i]*y[j])%p;
    for(int k=2*e-2;k>=e;k--){int c=pr[k];if(!c)continue;pr[k]=0;for(int i=0;i<e;i++)pr[k-e+i]=((pr[k-e+i]-c*poly[i])%p+p)%p;}
    pr.resize(e);MUL[a][b]=undig(pr);}
}
int NEG[64],INV[64];
int sub(int a,int b){return ADD[a][NEG[b]];}
typedef array<int,4> V;
int det4(V a,V b,V c,V d){int m[4][4];for(int j=0;j<4;j++){m[0][j]=a[j];m[1][j]=b[j];m[2][j]=c[j];m[3][j]=d[j];}
  int r=1;for(int col=0;col<4;col++){int piv=-1;for(int i=col;i<4;i++)if(m[i][col]){piv=i;break;}if(piv<0)return 0;
    if(piv!=col){for(int j=0;j<4;j++)swap(m[piv][j],m[col][j]);r=NEG[r];}
    r=MUL[r][m[col][col]];int iv=INV[m[col][col]];
    for(int i=col+1;i<4;i++){int f=MUL[m[i][col]][iv];if(!f)continue;for(int j=col;j<4;j++)m[i][j]=sub(m[i][j],MUL[f][m[col][j]]);}}
  return r;}
V norm(V v){for(int i=0;i<4;i++)if(v[i]){int iv=INV[v[i]];for(int j=0;j<4;j++)v[j]=MUL[v[j]][iv];return v;}return v;}
int main(int argc,char**argv){
  p=atoi(argv[1]);e=atoi(argv[2]);qs=atoi(argv[3]); // qs = subfield order q
  for(int i=4;i<argc;i++)poly.push_back(atoi(argv[i]));
  Q=1;for(int i=0;i<e;i++)Q*=p;build();
  for(int a=0;a<Q;a++){for(int b=0;b<Q;b++){if(ADD[a][b]==0)NEG[a]=b;if(MUL[a][b]==1)INV[a]=b;}}
  // sanity: field check
  for(int a=1;a<Q;a++){int cnt=0;for(int b=0;b<Q;b++)if(MUL[a][b]==1)cnt++;if(cnt!=1){printf("not a field\n");return 1;}}
  vector<int> Fq; for(int c=0;c<Q;c++){int x=c;for(int k=1;k<qs;k++)x=MUL[x][c];if(x==c)Fq.push_back(c);} // c^q=c
  if((int)Fq.size()!=qs){printf("bad subfield %zu\n",Fq.size());return 1;}
  vector<V> pts; map<V,int> pid;
  for(int code=0;code<Q*Q*Q*Q;code++){V v;int c=code;for(int i=0;i<4;i++){v[i]=c%Q;c/=Q;}if(v==V{0,0,0,0})continue;if(norm(v)==v){pid[v]=pts.size();pts.push_back(v);}}
  // lines via RREF
  vector<pair<V,V>> lines;
  for(int c1=0;c1<4;c1++)for(int c2=c1+1;c2<4;c2++){
    vector<int> f1,f2; for(int j=c1+1;j<4;j++)if(j!=c2)f1.push_back(j); for(int j=c2+1;j<4;j++)f2.push_back(j);
    int n1=f1.size(),n2=f2.size(); int t1=1,t2=1;for(int i=0;i<n1;i++)t1*=Q;for(int i=0;i<n2;i++)t2*=Q;
    for(int a=0;a<t1;a++)for(int b=0;b<t2;b++){V r1{0,0,0,0},r2{0,0,0,0};r1[c1]=1;r2[c2]=1;int x=a;for(int j:f1){r1[j]=x%Q;x/=Q;}x=b;for(int j:f2){r2[j]=x%Q;x/=Q;}lines.push_back({r1,r2});}}
  printf("Q=%d q=%d points=%zu lines=%zu\n",Q,qs,pts.size(),lines.size());
  vector<V> W(6); W[0]={1,0,0,0};W[1]={0,1,0,0};W[2]={0,0,1,0};W[3]={0,0,0,1};W[4]={1,1,1,1};
  long arcs=0,sols=0,skewlines=0; bool printed=false;
  for(auto&w6:pts){ W[5]=w6; bool ok=true;
    for(int a=0;a<6&&ok;a++)for(int b=a+1;b<6&&ok;b++)for(int c=b+1;c<6&&ok;c++)for(int d=c+1;d<6&&ok;d++)if(!det4(W[a],W[b],W[c],W[d]))ok=false;
    if(!ok)continue; arcs++;
    for(auto&L:lines){ bool sk=true;
      for(int a=0;a<6&&sk;a++)for(int b=a+1;b<6&&sk;b++)if(!det4(L.first,L.second,W[a],W[b]))sk=false;
      if(!sk)continue; skewlines++;
      // points of line: r1 + x r2 (x in F_Q), and r2
      vector<V> lp; for(int x=0;x<Q;x++){V v;for(int j=0;j<4;j++)v[j]=ADD[L.first[j]][MUL[x][L.second[j]]];lp.push_back(v);} lp.push_back(L.second);
      auto good=[&](const V&v){for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)if(!det4(W[a],W[b],W[c],v))return false;return true;};
      vector<char> g(lp.size()); for(size_t i=0;i<lp.size();i++)g[i]=good(lp[i]);
      for(size_t i=0;i<lp.size();i++)if(g[i])for(size_t j=0;j<lp.size();j++)if(j!=i&&g[j])for(int lam=1;lam<Q;lam++){
        V P=lp[i],R; for(int k=0;k<4;k++)R[k]=MUL[lam][lp[j][k]];
        bool all=true; for(int c:Fq){if(!c)continue;V v;for(int k=0;k<4;k++)v[k]=ADD[P[k]][MUL[c][R[k]]];if(!good(v)){all=false;break;}}
        if(all){sols++; if(!printed){printed=true; if(getenv("FIRST")){printf("SOLUTION w6=(%d,%d,%d,%d) P=(%d,%d,%d,%d) R=(%d,%d,%d,%d)\n",w6[0],w6[1],w6[2],w6[3],P[0],P[1],P[2],P[3],R[0],R[1],R[2],R[3]);exit(0);}printf("SOLUTION w6=(%d,%d,%d,%d) P=(%d,%d,%d,%d) R=(%d,%d,%d,%d)\n",w6[0],w6[1],w6[2],w6[3],P[0],P[1],P[2],P[3],R[0],R[1],R[2],R[3]);}}
      }
    }
  }
  printf("6-arcs(w6 choices)=%ld skew lines total=%ld solutions(ordered,with multiplicity)=%ld\n",arcs,skewlines,sols);
}
