s=open('game5.cpp').read()
a=s.index("struct Enum{"); b=s.index("S canon(")
new='''struct Enum{
  int m; const S&s; const S&T; long long cap; vector<S>*out; long long cnt=0; long long maxsteps=300000;
  vector<int> cells,x,eSum,uni,lim; vector<vector<int>> sufE,doneAt; int tot=0; long long steps=0; bool over=false,stepover=false;
  vector<int> act; vector<int> un,in; int F;
  Enum(int m,const S&s,const S&T,long long cap,vector<S>*o):m(m),s(s),T(T),cap(cap),out(o){F=1<<m;}
  bool run(){
    uni.assign(F,0);lim.assign(F,0);un.assign(F,0);in.assign(F,0);x.assign(F,0);eSum.assign(m,0);
    for(int A=1;A<F;A++){for(int c=1;c<F;c++)if(c&A)uni[A]+=s[c];lim[A]=uni[A]+R-NEED;}
    for(int c=1;c<F;c++) if(s[c]-T[c]>0)cells.push_back(c);
    sort(cells.begin(),cells.end(),[&](int a,int b){int p=__builtin_popcount(a),q=__builtin_popcount(b);return p!=q?p>q:a<b;});
    sufE.assign(cells.size()+1,vector<int>(m,0)); doneAt.resize(cells.size()+1);
    for(int i=(int)cells.size()-1;i>=0;i--){sufE[i]=sufE[i+1];for(int e=0;e<m;e++)if(cells[i]>>e&1)sufE[i][e]+=s[cells[i]]-T[cells[i]];}
    for(int A=1;A<F;A++){int l=0;for(size_t i=0;i<cells.size();i++)if((cells[i]&A)==A)l=i+1;doneAt[l].push_back(A);}
    rec(0); return !stepover;
  }
  void rec(size_t i){
    if(over)return; if(++steps>maxsteps){over=stepover=true;return;}
    for(int e=0;e<m;e++) if(eSum[e]+sufE[i][e]<P)return;
    size_t keep=act.size(); bool bad=false;
    for(int A:doneAt[i]) if(in[A]==0){ if(__builtin_popcount(A)<=2||un[A]>lim[A]){bad=true;break;} act.push_back(A);}
    if(!bad){
    if(i==cells.size()){ cnt++; if(out){S n(2*F,0);for(int c=1;c<F;c++){n[c]=s[c]-x[c];n[c|F]=x[c];}n[F]=R-tot;out->push_back(n);} if(cnt>=cap)over=true; }
    else{ int c=cells[i],mx=min(s[c]-T[c],R-tot);
      for(int A:act) if(A&c)mx=min(mx,lim[A]-un[A]);
      for(int v=mx;v>=0&&!over;v--){ add(c,v);x[c]=v; rec(i+1); add(c,-v);} x[c]=0; }
    }
    act.resize(keep);
  }
  void add(int c,int v){ if(!v)return; tot+=v;for(int e=0;e<m;e++)if(c>>e&1)eSum[e]+=v; for(int A=1;A<F;A++){if(A&c)un[A]+=v;if((A&c)==A)in[A]+=v;}}
};
'''
s=s[:a]+new+s[b:]
s=s.replace("Enum e(m,s,bT,1e9,&ch); e.run();","Enum e(m,s,bT,1e9,&ch); e.maxsteps=1e9; e.run();")
s=s.replace("if(bT.empty())return false;",'if(bT.empty()){printf("NOT m=%d\\n",m);return false;}')
open('game6.cpp','w').write(s)
