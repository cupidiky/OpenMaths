"""Build the streaming replay candidate using the pinned machine library."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
upstream = root / ".oma-upstream"
source = upstream / "proofs/ComplexityTheory.P_ne_NP.R2.H2.lean"
lines = source.read_text(encoding="utf8").splitlines()
previous = (root / "proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean").read_text(encoding="utf8")
pin = (root / "tools/pinning.lean.inc").read_text(encoding="utf8")
app = (root / "tools/replay.lean.inc").read_text(encoding="utf8")


def part(text, start, stop):
    pos = text.index(start)
    return text[pos:text.index(stop, pos)]


header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2

-- Bounded streaming replay. Library excerpted from @NotoriousPyro's
-- ComplexityTheory.P_ne_NP.R2.H2, lefttosolve2/open-math-agents commit
-- 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: new import, subset of library, new size-controlled loop
-- and application. The original library attribution follows.
"""
assert lines[1728] == "end OMA.PolyTimeLib"
assert lines[3830] == "end BoundedWitness"
assert lines[4249] == "namespace WitnessMachinePrimitives"
assert lines[4654] == "end AddressMachine"
assert lines[4840] == "end CounterMachine"
growth = part(previous, "theorem isPolyTime_linearGrowth ", "end OMA.PolyTimeLib")
operations = part(pin, "private abbrev W ", "private def chunk ")
library = "\n".join(lines[2:1728] + [growth] + lines[1728:3831] +
                    lines[4249:4655] + lines[4659:4662] + lines[4807:4841])
code = header + library + "\n\n" + app.replace("-- COMMON", operations)
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
    raise ValueError("Check forbidden tokens")
for folder in (root, upstream):
    dest = folder / "proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H3.lean"
    if dest.exists() and not dest.read_text(encoding="utf8").startswith(header):
        raise FileExistsError(dest)
    dest.write_bytes(code.encode("utf8"))
