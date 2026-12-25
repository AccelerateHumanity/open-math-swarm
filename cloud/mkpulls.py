# Build $HOME/lab/pulls.tsv, the commit messages of all Formal Conjectures pull requests, from a git copy made with:
#   git init --bare $HOME/lab/pulls.git; git -C $HOME/lab/pulls.git fetch --filter=tree:0 https://github.com/google-deepmind/formal-conjectures "refs/heads/main:refs/heads/main" "refs/pull/*/head:refs/pr/*"
import subprocess,pathlib,concurrent.futures as c
g=str(pathlib.Path.home()/"lab/pulls.git")
refs=subprocess.run(["git","-C",g,"for-each-ref","--format=%(refname) %(committerdate:short)","refs/pr"],capture_output=True,text=True).stdout.split("\n")
def f(l):
    if not l: return
    r,d=l.split(" ")
    m=subprocess.run(["git","-C",g,"log","-n","15","--no-merges","--format=%s %b","main.."+r],capture_output=True).stdout.decode("utf8","replace")
    return r.split("/")[-1]+"\t"+d+"\t"+" ".join(m.split())[:3000]
with c.ThreadPoolExecutor(4) as e: rows=[x for x in e.map(f,refs) if x]
rows.sort(key=lambda x:int(x.split("\t")[0]))
p=pathlib.Path.home()/"lab/pulls.tsv"; t=p.with_suffix(".tmp"); t.write_text("\n".join(rows)+"\n",encoding="utf-8"); t.replace(p); print(len(rows))
