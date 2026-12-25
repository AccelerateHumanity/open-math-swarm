# Environment
- 4 CPUs, 15 GB memory, about 48 GB disk free after setup
- cloud/setup.sh finished in about 5 minutes (prebuilt Mathlib files)
- Blocked hosts: data.palomar-registry.org, zenodo.org, api.semanticscholar.org (arxiv.org is read through the bulk copy)
- Workflow tool: available; cloud/papers.js runs with at most 10 agents
- Checker self-test: all 9 cases as expected ($HOME/.elan/bin must be on PATH when run_tests.py is started by hand; cloud/leancheck.py sets it itself)
