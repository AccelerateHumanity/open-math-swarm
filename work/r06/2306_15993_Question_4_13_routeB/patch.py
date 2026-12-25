s=open('grow.cpp').read()
a=s.index("  if(!am){"); b=s.index("  sizes[D.size()]++")
new='''  if(!am){ nonample++;
   // full maximality: any permutation (adjacent or not) that can be added?
   bool mx=true; if(n<=8){P q(n);iota(q.begin(),q.end(),0);do{if(!D.count(q)&&ins(q,false)){mx=false;break;}}while(next_permutation(q.begin(),q.end()));}
   int p=0;string cs;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!inv[j*n+i]){p++;cs+=" "+to_string(i)+to_string(j);}
   // crossing class pairs
   int cr=0;vector<array<int,2>>pr;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)pr.push_back({i,j});
   vector<vector<int>> pos;for(auto&q:D){vector<int>r(n);for(int i=0;i<n;i++)r[q[i]]=i;pos.push_back(r);}
   for(size_t u=0;u<pr.size();u++)for(size_t w=u+1;w<pr.size();w++){int m=0;for(auto&r:pos)m|=1<<((r[pr[u][0]]<r[pr[u][1]])*2+(r[pr[w][0]]<r[pr[w][1]]));if(m==15)cr++;}
   auto key=make_tuple((int)mx,(int)D.size()); auto&e=best[key]; e.first++; if(e.second.empty())e.second="const"+cs+" cross "+to_string(cr);
  }
'''
s=s[:a]+new+s[b:]
s=s.replace("map<int,int> sizes;","map<int,int> sizes; map<tuple<int,int>,pair<int,string>> best;")
s=s.replace('puts("");}\n','puts("");}\n') 
i=s.rindex("}")
s=s[:i]+' int c2=0,last=-1;for(auto&b:best){int mx=get<0>(b.first);if(mx!=last)c2=0,last=mx;if(c2++<8)printf("  max=%d size %d count %d: %s\\n",mx,get<1>(b.first),b.second.first,b.second.second.c_str());}\n}'
open('grow2.cpp','w').write(s)
