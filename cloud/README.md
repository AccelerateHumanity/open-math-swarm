# Running a slice of the swarm on a cloud machine

One session works through one slice of the open-problem queue. A slice is a file in `cloud/run/`.

1. **Set up** (5 to 10 minutes, safe to repeat): `bash cloud/setup.sh`. It installs Lean, checks out
   Formal Conjectures at the pinned commit with Mathlib's prebuilt files under `$HOME/lab`, and adds
   this repository's checker.
2. **Test the checker**: `python3 checker/run_tests.py $HOME/lab/fc $HOME/lab/test-out` must report every case as expected.
3. **Save as you go**: run `bash cloud/sync.sh NAME` in the background. Every eight minutes it commits
   `work/NAME/` and pushes it to the branch `cloud/NAME`. Never push to `main` and never open a pull request.
4. **Run the slice** with the Workflow tool: `scriptPath` = the absolute path of `cloud/run/NAME.js`,
   `args` = `{"root": "<absolute path of this repository>", "lab": "<absolute path of $HOME/lab>"}`.
5. When it ends, run `bash cloud/sync.sh NAME once` and report.

What ends up where:

| Path | Content |
|---|---|
| `work/NAME/items/` | one JSON result per problem file |
| `work/NAME/triage/`, `deep/`, `verify/` | write-ups and referee reports |
| `work/NAME/accepted/` | proofs the checker accepted, with the checker's record |
| `work/NAME/final/` | the editor's public entry for each accepted proof |

These notes are unreviewed. A result reaches `results/` on `main` only after the public CI has checked
the proof again and the reviews, including two separate searches for earlier solutions, are done.

House rules for every agent:

- A wrong claim is far worse than no claim. "No progress" is a fine result for a famous hard problem.
- First find out whether the problem has already been solved, and credit whoever did it.
- Files become public: no personal details, no credentials, no machine names.
