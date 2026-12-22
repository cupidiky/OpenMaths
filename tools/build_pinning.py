"""Assemble the SAT prefix construction against the pinned upstream library."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
checkout = root / ".oma-upstream"
base = "ComplexityTheory.P_ne_NP."
node = base + "R1.H2.R2.H2.R2"
parent = (checkout / "reductions" / (node + ".lean")).read_text(encoding="utf8")
src = (checkout / "proofs" / (base + "R2.H1.lean")).read_text(encoding="utf8").splitlines()
other = (checkout / "proofs" / (base + "R2.H2.lean")).read_text(encoding="utf8").splitlines()
header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2

-- Prefix constraints for the unary 3-CNF encoding.
-- Reuses @NotoriousPyro's machine library in ComplexityTheory.P_ne_NP.R2.H1
-- and tail machine in R2.H2, lefttosolve2/open-math-agents
-- 0ef96307bebb118f2886696a0620199afdf0c5dc, Apache-2.0.
-- The import, selection of lemmas, iteration bound and application have changed.
"""

# Permit a larger per-step increment, provided it is controlled by an
# input-bounded quantity plus the remaining clock.
start = src.index(next(line for line in src if line.startswith("theorem isPolyTime_iterate ")))
end = src.index("end OMA.PolyTimeLib", start)
loop = "\n".join(src[start:end])


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(old)
    return text.replace(old, new)


loop = replace(loop, "isPolyTime_iterate ", "isPolyTime_linearGrowth ")
loop = replace(loop, "(c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c)",
    """(μ : α → ℕ) (hμ : ∀ a, μ a ≤ (bitEncode a).length)
    (hstep : ∀ a, μ (s a) ≤ μ a + 1)
    (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + (9 * μ a + 24))""")
loop = replace(loop, "have loop : ∀ (u", "have loop : ∀ (c : ℕ) (u")
loop = replace(loop, "      (bitEncode a).length + c * u.length ≤ Lb →",
    "      9 * (μ a + u.length) + 24 ≤ c → (bitEncode a).length + c * u.length ≤ Lb →")
loop = replace(loop, "    intro u\n    induction u", "    intro c u\n    induction u")
loop = replace(loop, "intro a Lb o hL", "intro a Lb o hcap hL", 2)
loop = replace(loop, "have h5 := ih (s a) Lb none hsa",
    "have h5 := ih (s a) Lb none (by have := hstep a; rw [List.length_cons] at hcap; omega) hsa")
loop = replace(loop, "Polynomial.C (1 + c)", "(1 + (18 * Polynomial.X + 24))", 9)
loop = replace(loop, "    set Lb := (1 + c) * n with hLb",
    """    let c := 18 * n + 24
    have cap : 9 * (μ p.1 + p.2.length) + 24 ≤ c := by
      have bound : μ p.1 ≤ A.length := hμ p.1
      unfold c
      omega
    set Lb := (1 + (18 * n + 24)) * n with hLb""")
loop = replace(loop, "      rw [hLb, Nat.add_mul, Nat.one_mul]",
    "      change A.length + c * p.2.length ≤ (1 + c) * n\n      rw [Nat.add_mul 1 c n, Nat.one_mul]")
loop = replace(loop, "loop p.2 p.1 Lb (some false) hL", "loop c p.2 p.1 Lb (some false) cap hL")
library = "\n".join(src[1:end] + [loop] + src[end:2220] + src[2957:2981] + src[3004:3198]
                    + src[3424:3569] + ["end WitnessMachinePrimitives"])
tail = "\n".join(other[4807:4838])
tail = re.sub(r"𝓾\s+", "List.tail ", tail)
tail = re.sub(r"𝒥\s+", "List.map ", tail)
tail = re.sub(r"simp only \[𝒷.*", "simp only [List.map_id, Polynomial.eval_one]", tail)
definitions = parent.split("def H2 : Prop :=\n", 1)[1].split("  ∃ pin :", 1)[0]
definitions = re.sub(r"^  let (\w+)", r"private def \1", definitions, flags=re.M)
definitions = re.sub(r"private def (Lit|Clause) ", r"private abbrev \1 ", definitions).replace("private def ", "private noncomputable def ")
app = (root / "tools/pinning.lean.inc").read_text(encoding="utf8")
result = header + library + "\n\n" + app.replace("-- MACHINE", tail).replace("-- PARSER", definitions)
for directory in (root, checkout):
    path = directory / "proofs" / (node + ".H2.lean")
    if path.exists() and not path.read_text(encoding="utf8").startswith(header):
        raise FileExistsError(path)
    path.write_bytes(result.encode("utf8"))
