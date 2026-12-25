"""Run a computation with a time limit, a memory limit and a cap on how many run at once.

Usage: python3 cloud/run.py <timeout_seconds> <command> [args...]
"""
import fcntl
import os
import pathlib
import resource
import signal
import subprocess
import sys
import time

SLOTS = max(2, (os.cpu_count() or 4) - 1)
if not (pathlib.Path(os.environ.get("SWARM_LAB", pathlib.Path.home() / "lab"))
        / "fc/.lake/build/lib/lean/FormalConjecturesUtil.olean").exists():
    SLOTS = 2  # Mathlib is still being compiled and needs most of the memory
MEMORY = 3 * 2**30
MAX_WAIT = 300


def take_slot(name, slots, wait):
    d = pathlib.Path(os.environ.get("SWARM_LAB", pathlib.Path.home() / "lab")) / "slots"
    d.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    while True:
        for i in range(slots):
            f = open(d / f"{name}{i}.lock", "a+")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except OSError:
                f.close()
        if time.time() - t0 > wait:
            return None
        time.sleep(1)


def main():
    if len(sys.argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    limit = min(float(sys.argv[1]), 1800.0)
    slot = take_slot("run", SLOTS, MAX_WAIT)
    if slot is None:
        print("[run] no free compute slot after 5 minutes; try again later", file=sys.stderr)
        return 75

    def child():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

    p = subprocess.Popen(sys.argv[2:], preexec_fn=child)
    try:
        return p.wait(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        print(f"[run] stopped after {limit:.0f} s", file=sys.stderr)
        return 124


if __name__ == "__main__":
    sys.exit(main())
