"""Assemble the exponential-padding verifier over the pinned finite-machine library."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
upstream = root / ".oma-upstream"
src = (upstream / "proofs/ComplexityTheory.P_ne_NP.R2.H2.lean").read_text(encoding="utf8")
pin = (root / "tools/pinning.lean.inc").read_text(encoding="utf8")
replay = (root / "tools/replay.lean.inc").read_text(encoding="utf8")
app = (root / "tools/padding.lean.inc").read_text(encoding="utf8")
header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R11

-- Exponential padding verifier, using @NotoriousPyro's machine library from
-- ComplexityTheory.P_ne_NP.R2.H2, lefttosolve2/open-math-agents commit
-- 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: new import, selected library, new parser and binary test of padding.
-- Original credits follow.
"""
assert src.startswith("import OMAReductions.R_ComplexityTheory_P_ne_NP_R2\nimport Mathlib\n")
library = src.split("\n", 2)[2].split("/-- Unary certificate budget", 1)[0]
assert library.rstrip().endswith("simp [right, right.ne.symm]")
library += "end StreamingNumbers\n\n"
common = pin[pin.index("private abbrev W "):pin.index("private def chunk ")]
common += replay[replay.index("private def readBit "):replay.index("-- A tape stores")]
code = header + library + app.replace("-- COMMON", common)
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
    raise ValueError("Check forbidden tokens")
for folder in (root, upstream):
    dest = folder / "proofs/ComplexityTheory.P_ne_NP.R11.H2.lean"
    if dest.exists() and not dest.read_text(encoding="utf8").startswith(header):
        raise FileExistsError(dest)
    dest.write_bytes(code.encode("utf8"))
