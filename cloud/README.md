# Running a slice of the swarm on a cloud machine

One session works through one slice of the open-problem queue. A slice is a file in `cloud/run/`, such as
`q01`. It lists problem files with the statements nobody claims to have settled so far, what other people
claim about the same file, and what an earlier, shorter look found.

To start one, open a cloud session on this repository and say, with the slice you want:

> Read cloud/README.md and work through slice q01, start to finish, without asking questions. Use the
> Workflow tool with as many parallel agents as it allows.

To hunt conjectures from recent papers instead, see [below](#conjectures-from-papers).

## Steps for the session

1. **Set up** (5 to 10 minutes, safe to repeat): run `bash cloud/setup.sh` in the background at once and
   read `cloud/swarm.js` meanwhile. It installs Lean, checks out Formal Conjectures at the pinned commit
   with Mathlib's prebuilt files under `$HOME/lab`, and adds this repository's checker. If the network
   rules block a download, note the exact host and find another allowed way; everything depends on it.
2. **Write down the machine** in `work/NAME/environment.md`: CPUs, memory, free disk, how long setup
   took, blocked hosts, whether the Workflow tool is available. Run `bash cloud/sync.sh NAME once` to push
   it, because other sessions use it. If the push is refused, say so clearly in the report.
3. **Test the checker**: `python3 checker/run_tests.py $HOME/lab/fc $HOME/lab/test-out` must report every
   case as expected. If not, fix the cause first.
4. **Save as you go**: run `bash cloud/sync.sh NAME` in the background. Every eight minutes it commits
   `work/NAME/` and pushes it to the branch `cloud/NAME` (or `claude/NAME`, where only such branches are
   allowed). Never push to `main`, never open a pull request.
5. **Run the slice** with the Workflow tool: `scriptPath` = the absolute path of `cloud/run/NAME.js`,
   `args` = `{"root": "<absolute path of this repository>", "lab": "<absolute path of $HOME/lab>"}`. The
   script names the models (Opus 5.6 first, Opus 5.5 where 5.6 cannot finish a task); use no others.
   If the script fails on this machine, fix your copy of `cloud/swarm.js`, say what you changed, and run
   it again. Without a Workflow tool, run the same prompts with parallel Agent calls. After ten minutes,
   add to `environment.md` how many agents really run at once and what limits them.
6. **Finish** when every problem file of the slice has a result: `bash cloud/sync.sh NAME once`, then
   a short report: accepted proofs, problems found to be already solved (with references), formalization
   flaws, files not completed and why.

## Conjectures from papers

`cloud/batches/` holds open conjectures from recent arXiv papers, and `cloud/run/papers.json` deals the batches out to
sessions `p01`, `p02`, ... The steps are the same, with these differences:

- Start the workflow right after starting `cloud/setup.sh`: choosing problems and working on them does not need Lean.
  The checker says LEAN NOT READY until setup has finished (about five minutes with the prebuilt files).
- `scriptPath` = the absolute path of `cloud/papers.js`, `args` = `{"root": "...", "lab": "...", "name": "p01", "catalog": [the
  session's list from cloud/run/papers.json]}`.
- Sessions `p10` and later read papers instead of ready statements: pass their list as `"batches"` instead of `"catalog"`.
- The default network setting does not reach arxiv.org. `cloud/paper.py` reads papers from arXiv's public bulk copy on
  Google Cloud Storage, which the default setting allows.
- Results are in `work/NAME/<conjecture>/` (`result.json`, `writeup.md`, `solution.lean`), chosen problems in
  `work/NAME/scout/`. The two literature searches of the final review are done later, on a machine that reaches all sources.
- Finished when every batch has a scout result and every chosen conjecture a `result.json`.

## Second round

`cloud/run/r01.json`, `r02.json`, ... each hold a few conjectures. The first twelve are the best ones that round one chose
and had no time to work on; later ones are conjectures that specialists know by name. The steps are the same as above, with
these differences:

- `scriptPath` = the absolute path of `cloud/papers.js`; `args` = the content of `cloud/run/NAME.json` plus `"root"` and `"lab"`
  (absolute paths), as JSON values. The file sets `"deep": true`: three agents work on each conjecture at the same time, one looks
  for a counterexample, one for a proof, one comes at it from outside.
- Finished when every conjecture has a `result.json` for each route. If the machine still has time after that, start the script
  once more with only the conjectures whose best verdict is `partial`, and name the open step in `"why"`.

`cloud/run/s01.json`, `s02.json`, ... are lists of papers instead (October to mid-December 2026, not read in round one). Pass the
content of the file as `args` in the same way. The scouts print every conjecture and question of all their papers with
`cloud/paper.py --statements` and keep only those that specialists would care about; three agents work on the best of them.
Finished when every batch has a scout result and every chosen conjecture a `result.json`.

`cloud/run/f01.json`, `f02.json`, ... hold one to three well-known conjectures each and set `"focus": 3`: eight agents attack a
conjecture on different routes, a meeting pools what they learned (`work/NAME/<conjecture>_state1.md`), and two more rounds follow the best
ideas. Run them like the others. Finished when every conjecture has gone through its rounds or is settled.

`cloud/run/t01.json`, `t02.json`, ... are long proofs that exist on paper and need Lean. Run them with `cloud/team.js` instead of
`cloud/papers.js` (args = the content of the file plus `root` and `lab`): two referees check the argument, three architects cut it into
lemmas, one agent proves each lemma, and `cloud/assemble.py` puts the pieces together. The written proofs are in `cloud/briefs/`; they are
unreviewed. Finished when the checker prints PASS for the whole theorem, or when every piece has had its attempts.

`cloud/known.json.gz` is our copy of what public trackers list as solved or claimed (Left to Solve, Papers With Lean, VibeMathed, qed.bot,
[MathDB](https://mathdb.com) (CC BY 4.0, state of September 2026) and others). `cloud/prior.py` looks things up in it. `cloud/archive_he.json.xz`
holds titles and abstracts of 10,291 short papers that Zixuan He put on Zenodo between November 30 and December 18, 2026 (metadata: CC0);
many answer open questions, so always call `prior.py` with `--authors` (surnames of the source paper's authors) as well.

What ends up where:

| Path | Content |
|---|---|
| `work/NAME/items/` | one JSON result per problem file |
| `work/NAME/triage/`, `deep/`, `verify/` | write-ups and referee reports |
| `work/NAME/accepted/` | proofs the checker accepted, with the checker's record |
| `work/NAME/final/` | the editor's public entry for each accepted proof |

These notes are unreviewed. A result reaches `results/` on `main` only after the public CI has checked
the proof again and the reviews, including two separate searches for earlier solutions, are done.

## House rules for every agent

- A wrong claim is far worse than no claim. "No progress" is a fine result for a famous hard problem.
- First find out whether the problem has already been solved, and credit whoever did it.
- Files become public: no personal details, no credentials, no machine names.
