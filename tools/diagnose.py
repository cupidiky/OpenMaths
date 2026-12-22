"""Local elaboration diagnostics using just the pinned complexity definitions.

The generated modules are isolated from Lake and the official checker. Diagnostic
success does not replace an official check of the entire file against its import.
"""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
upstream = root / ".oma-upstream"
fc = upstream / ".oma/formal-conjectures"
comp = Path("FormalConjecturesForMathlib/Computability")
work = root / ".local/diagnostic"
(work / comp).mkdir(exist_ok=True, parents=True)
lean = root / ".local/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
deps = [str(d / ".lake/build/lib/lean") for d in (fc / ".lake/packages").iterdir() if d.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)] + deps), LEAN_NUM_THREADS="1")


def run(file, *args):
    print("Elaborating", file, flush=True)
    result = subprocess.run([lean, *args, file], cwd=work, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / (file.stem + ".log")).write_bytes(result.stdout)
    print(result.stdout.decode("utf8")[-2300:], flush=True)
    return result.returncode


for name in ("BitstringEncoding", "Complexity"):
    src = comp / (name + ".lean")
    obj = src.with_suffix(".olean")
    if not (work / obj).exists() or (work / obj).stat().st_mtime < (fc / src).stat().st_mtime:
        rc = run(fc / src, "-R", fc, "-o", obj)
        if rc:
            sys.exit(rc)

extra = """
import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases
"""
failed = False
for step in sys.argv[1:]:
    prefix = "ComplexityTheory.P_ne_NP."
    reduction = step.rsplit(".", 1)[1].startswith("R")
    folder = "reductions/" if reduction else "proofs/"
    path = root / (folder + prefix + step + ".lean")
    src = path.read_text(encoding="utf-8")
    target = step.rsplit(".", 1)[0] if reduction else step
    route, hyp = target.rsplit(".", 1)
    parent = (upstream / "reductions" / (prefix + route + ".lean")).read_text(encoding="utf-8")
    module = "R_" + (prefix + route).replace(".", "_")
    assert src.startswith("import OMAReductions." + module + "\n")
    header = parent[parent.index("namespace OMA." + module):].split("\nopen ")[1].splitlines()[0]
    definition = parent[parent.index("def " + hyp + " : Prop :="):].split("\n\n")[0]
    name = "OMA.R_" + (prefix + step).replace(".", "_") + ".main" if reduction else "OMA.solution"
    more = "import Mathlib.Data.Fintype.Pi\n" if reduction else ""
    test = (extra + more + f"\nnamespace OMA.{module}\nopen {header}\n" + definition +
            f"\nend OMA.{module}\n" + src.split("\n", 1)[1] + f"\n#print axioms {name}\n")
    diagnostic = Path("Test_" + step.replace(".", "_") + ".lean")
    (work / diagnostic).write_text(test, encoding="utf-8")
    failed |= bool(run(diagnostic))
sys.exit(int(failed))
