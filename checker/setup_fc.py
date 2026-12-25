"""Add the Swarm library and the trusted checker to a Formal Conjectures checkout.

Usage: python3 setup_fc.py <fc dir> <swarm dir>
"""
import pathlib
import shutil
import sys

fc, sw = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
lake = fc / "lakefile.toml"
text = lake.read_text(encoding="utf-8")
if 'name = "Swarm"' not in text:
    text += '\n[[lean_lib]]\nname = "Swarm"\nglobs = ["Swarm.+"]\n'
    lake.write_text(text, encoding="utf-8")
(fc / "Swarm").mkdir(exist_ok=True)
(fc / "SwarmChecker").mkdir(exist_ok=True)
shutil.copy(sw / "checker" / "Checker.lean", fc / "SwarmChecker" / "Checker.lean")
print("Swarm library and checker installed in", fc)
