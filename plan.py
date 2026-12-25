import json, subprocess, sys
import os
if os.path.exists('only.json'):
    L = json.load(open('only.json')); json.dump([L[i::16] for i in range(16)], open('shards.json', 'w')); print(L); sys.exit()
Q = '''open conjectures lean proofs|solved conjectures|open math problems AI proofs|arxiv conjecture counterexample|conjecture disproof lean|autonomous mathematical results|open problems lean4|AI mathematics results
math discoveries agents|conjecture proofs|formal proof conjecture arXiv|open questions arxiv|counterexamples conjectures|ai math research|lean4 proofs open problems|erdos problems proofs|autoformalization conjectures|graph theory conjecture proof
combinatorics conjecture lean|mathematics AI generated proofs|open problem solved Claude|open problem solved GPT|math research agent results|counterexample lean4|proof of a conjecture|disproof of a conjecture|resolved open questions mathematics
number theory conjecture lean|group theory conjecture lean|topology open question lean|unsolved problems mathematics AI|math proofs repository arxiv|research mathematics autonomous agent|conjecture resolution lean|formal papers lean arxiv|mathlib open conjectures
verified proofs of open problems|AI proofs arXiv problems|math-results|solved open problems|open-problems|math swarm|conjectures counterexamples computer search|theorem proving open problems results|lean verified mathematics results 2026'''.replace('\n', '|').split('|')
R = {}
for q in Q:
    cur = None
    for _ in range(3):
        a = ['gh', 'api', 'graphql', '-f', f'q={q} pushed:>2026-07-01 fork:false', '-f', 'query=query($q:String!,$c:String){search(query:$q,type:REPOSITORY,first:100,after:$c){pageInfo{endCursor hasNextPage} nodes{... on Repository{nameWithOwner diskUsage}}}}']
        if cur: a += ['-f', 'c=' + cur]
        r = subprocess.run(a, capture_output=True, text=True)
        if r.returncode: print(q, r.stderr[:200], file=sys.stderr); break
        s = json.loads(r.stdout)['data']['search']
        for x in s['nodes']: R[x['nameWithOwner']] = x['diskUsage'] or 0
        if not s['pageInfo']['hasNextPage']: break
        cur = s['pageInfo']['endCursor']
for x in json.load(open('repos.json')): R.setdefault(x, 0)
R = {k: v for k, v in R.items() if not k.lower().startswith('acceleratehumanity/')}
BIG = 'lefttosolve2/open-math-agents'; R.pop(BIG, None)
L = sorted(R, key=lambda k: -R[k]); N = 19
json.dump([L[i::N] for i in range(N)] + [[BIG]], open('shards.json', 'w')); print(len(L), 'repositories')
