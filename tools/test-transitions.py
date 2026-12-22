"""Check the exact list transitions and parser while the TM library builds.

This uses the pinned Mathlib iterate module. No OMA verdict is inferred.
"""
import os
from pathlib import Path
import subprocess

project = Path(__file__).resolve().parents[1]
local = project / ".local"
lean = local / "elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
packages = project / ".oma-upstream/.oma/formal-conjectures/.lake/packages"
paths = [str(p / ".lake/build/lib/lean") for p in packages.iterdir() if p.is_dir()]
stem = project / "proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2"
pin = Path(str(stem) + ".H2.lean").read_text(encoding="utf-8").split("namespace OpenMaths.SatPrefix\n")[1]
step = Path(str(stem) + ".H3.lean").read_text(encoding="utf-8").split("namespace OpenMaths.PrefixIteration\n")[1]


def segment(text, start, stop):
    pos = text.index(start)
    return text[pos:text.index(stop, pos)]


spec = "\n".join([
    "import Mathlib.Logic.Function.Iterate",
    "set_option autoImplicit false",
    "namespace OpenMaths.PrefixIteration",
    segment(step, "private abbrev Word", "private theorem time_advance"),
    segment(step, "private theorem run ", "theorem driver"),
    "#print axioms run",
    "end OpenMaths.PrefixIteration",
    "namespace OpenMaths.SatPrefix",
    segment(pin, "private abbrev W ", "private theorem size "),
    segment(pin, "private def chunk ", "private theorem move_time"),
    segment(pin, "private def coded ", "private theorem pin_time"),
    segment(pin, "private abbrev Lit ", "theorem driver"),
    "#print axioms pin_spec",
    "end OpenMaths.SatPrefix",
])
file = local / "transitions.lean"
file.write_text(spec, encoding="utf-8")
result = subprocess.run([lean, file.name], cwd=local, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                        env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(paths)))
(project / "checks/transitions.log").write_bytes(result.stdout)
print(result.stdout.decode("utf-8"))
raise SystemExit(result.returncode)
