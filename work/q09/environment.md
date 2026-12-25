# Machine for slice q09

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start (49 GB after setup).
- Workflow tool: available; at most 8 agents run at once per workflow. It was started before setup had finished.
- Setup: about three minutes in total, from the prebuilt files in this repository's release `lab`. The first run stopped
  after a dropped connection during the download; a second run of `cloud/setup.sh` succeeded.
- `cloud/setup.sh` does not create `fc-main` (current Formal Conjectures main branch), which the prompts mention: it was cloned
  by hand, with pull requests 8561, 8210, 11199, 8626 and 9219 as branches `pr/NUMBER`.
- Seen blocked: `cache.mathlib.org`, `reservoir.lean-lang.org`, `zenodo.org`, `data.palomar-registry.org`. Consequence: Zenodo
  and the Palomar registry were not searched directly, so the literature searches of this slice are weaker than intended.
