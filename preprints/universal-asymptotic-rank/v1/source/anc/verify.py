"""Reproduce the finite arithmetic checks. Use -v to show each margin."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE to enable the checks.")

folder = Path(__file__).resolve().parent
checks = ("rows", "four", "edges", "sevenlow", "upper7", "angles")
for name in checks:
    print(f"{name}.py", end=" ", flush=True)
    log = StringIO()
    with redirect_stdout(log):
        run_path(str(folder / (name + ".py")), run_name="__main__")
    print("passed")
    if "-v" in sys.argv:
        print(log.getvalue(), end="")
print("All finite arithmetic checks passed.")
