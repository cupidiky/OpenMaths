"""Assemble the self-contained OMA step from the credited TM library and our proof."""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
checkout = root / ".oma-upstream"
original = checkout / "proofs/ComplexityTheory.P_ne_NP.R2.H1.lean"
lines = original.read_text(encoding="utf-8").splitlines()
assert lines[2419] == lines[3004] == "end OMA.PolyTimeLib"
assert lines[3197] == "end PnpBitLists"
assert lines[2985].startswith("lemma length_encodePosNum_succ")
library = lines[1:2420] + lines[2957:2985] + lines[3004:3198]
declaration = "ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H3"
file_name = declaration + ".lean"
header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2

-- Bounded iteration for prefix search. The machine library below is excerpted
-- from @NotoriousPyro's ComplexityTheory.P_ne_NP.R2.H1 at lefttosolve2/open-math-agents
-- commit 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: adjust import, omit unused sections and replace the application.
-- Original attribution and library description follow.
"""
application = (root / "tools/iteration.lean.inc").read_text(encoding="utf-8")
result = header + "\n".join(library) + "\n\n" + application
for directory in (root, checkout):
    dest = directory / "proofs" / file_name
    if dest.exists() and not dest.read_text(encoding="utf-8").startswith(header):
        raise FileExistsError(dest)
    dest.write_bytes(result.encode("utf-8"))
