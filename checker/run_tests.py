"""Run the checker on checker/tests and compare each verdict with the expected one.

Usage: python3 run_tests.py <fc dir> <out dir>
"""
import json
import pathlib
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
fc, out = sys.argv[1], pathlib.Path(sys.argv[2])
subprocess.run([sys.executable, str(here / "ci_check.py"), fc, str(here / "tests"), str(out)], check=True)
wrong = 0
for t in sorted((here / "tests").glob("*.json")):
    want = json.loads(t.read_text(encoding="utf-8"))
    got = json.loads((out / t.name).read_text(encoding="utf-8"))
    good = got.get("ok") is want["expect_ok"] and got.get("stage") == want["expect_stage"]
    wrong += not good
    print(("as expected " if good else "WRONG       ") + f"{t.stem}: ok={got.get('ok')} stage={got.get('stage')}"
          + ("" if good else f" (expected ok={want['expect_ok']} stage={want['expect_stage']})"))
    if not good:
        print(json.dumps({k: got.get(k) for k in ("error", "checker", "replay", "build_log")}, indent=1)[-3000:])
sys.exit(1 if wrong else 0)
