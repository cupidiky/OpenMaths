"""Stage the two local R13 leaves and specialize the credited two-output machine."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
up = root / ".oma-upstream"
base = "proofs/ComplexityTheory.P_ne_NP."
source = (up / (base + "R17.H2.lean")).read_text(encoding="utf8")
header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R13

-- Specialization of @TunaTuskW's ComplexityTheory.P_ne_NP.R17.H2 from
-- lefttosolve2/open-math-agents 0ef96307bebb118f2886696a0620199afdf0c5dc
-- (Apache-2.0). Changed import and target, specialized the output words.
-- Original attribution follows."""
before = """theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17.H2 := by
  intro D ⟨M⟩ a b"""
after = """theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13.H3 := by
  intro D ⟨M⟩
  let a : List Bool := []
  let b := [true]"""
assert source.count(before) == 1
body = header + "\n" + source.split("\n", 1)[1].replace(before, after)
path = root / (base + "R13.H3.lean")
if path.exists() and not path.read_text(encoding="utf8").startswith(header):
    raise FileExistsError(path)
path.write_bytes(body.encode("utf8"))
for name, marker in [("R13.H2", "-- The empty-input verifier"), ("R13.H3", "-- Specialization of")]:
    rel = base + name + ".lean"
    content = (root / rel).read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|native_decide)\b", content):
        raise ValueError("Check forbidden tokens")
    dest = up / rel
    if dest.exists() and marker not in dest.read_text(encoding="utf8"):
        raise FileExistsError(dest)
    dest.write_bytes(content)
