"""Assemble the padded verifier embedding from the credited R2 library and local lemmas."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
upstream = root / ".oma-upstream"
src = (upstream / "proofs/ComplexityTheory.P_ne_NP.R2.H2.lean").read_text(encoding="utf8")
pin = (root / "tools/pinning.lean.inc").read_text(encoding="utf8")
replay = (root / "tools/replay.lean.inc").read_text(encoding="utf8")
app = (root / "tools/embedding.lean.inc").read_text(encoding="utf8")

header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2

-- Embedding an NP verifier in a padded table. Library from @NotoriousPyro's
-- ComplexityTheory.P_ne_NP.R2.H2, lefttosolve2/open-math-agents commit
-- 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: new import, selected library, new lookup and application.
-- Original credits follow.
"""
assert src.startswith("import OMAReductions.R_ComplexityTheory_P_ne_NP_R2\nimport Mathlib\n")
lib = src.split("\n", 2)[2].split("theorem time_bool_eq :", 1)[0]
assert lib.rstrip().endswith("cases a <;> rfl") and lib.count("namespace StreamingNumbers") == 1
lib += "end StreamingNumbers\n\n"
common = pin[pin.index("private abbrev W "):pin.index("private def chunk ")]
common += replay[replay.index("private def readBit "):replay.index("-- A tape stores")]
code = header + lib + app.replace("-- COMMON", common)
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
    raise ValueError("Check forbidden tokens")
for folder in (root, upstream):
    dest = folder / "proofs/ComplexityTheory.P_ne_NP.R2.H3.R2.H2.lean"
    if dest.exists() and not dest.read_text(encoding="utf8").startswith(header):
        raise FileExistsError(dest)
    dest.write_bytes(code.encode("utf8"))
