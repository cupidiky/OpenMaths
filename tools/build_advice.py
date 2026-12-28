"""Assemble the suffix-ignoring advice decoder for the local counting reduction."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
upstream = root / ".local/current"
target = "ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R4"
reduction = Path("reductions") / (target + ".lean")
if (root / reduction).read_bytes() != (upstream / reduction).read_bytes():
    raise ValueError("Different reduction sources")
src = (root / ".oma-upstream/proofs/ComplexityTheory.P_ne_NP.R2.H2.lean").read_text(encoding="utf8")
header = """import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4

-- Ignoring an arbitrary advice suffix. Library from @NotoriousPyro's
-- ComplexityTheory.P_ne_NP.R2.H2, lefttosolve2/open-math-agents commit
-- 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: new import, selected library, application to advice decoding.
-- Original credits follow.
"""
assert src.startswith("import OMAReductions.R_ComplexityTheory_P_ne_NP_R2\nimport Mathlib\n")
library = src.split("\n", 2)[2].split("end PnpFrames", 1)[0] + "end PnpFrames\n\n"
assert "theorem split_encoded " in library and "theorem isPolyTime_splitField " in library
app = """open ComplexityTheory BitstringEncoding OMA.PolyTimeLib PnpFrames in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4.H2 := by
  intro test ht
  let pack : List Bool × List Bool → List Bool := fun t => bitEncode t.1 ++ (false :: t.2)
  let run : List Bool × List Bool → Bool := fun t => test ((splitField t.1).1,t.2)
  have read : IsPolyTime (fun w : List Bool => (splitField w).1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_splitField
  have fstTime : IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) := isPolyTime_fst
  have sndTime : IsPolyTime (Prod.snd : List Bool × List Bool → List Bool) := isPolyTime_snd
  have first := isPolyTime_comp' read fstTime
  have combined := isPolyTime_comp' ht (isPolyTime_pair first sndTime)
  have fast : IsPolyTime run := combined
  have size (a : List Bool) : (bitEncode a).length = 3 * a.length := by
    induction a with
    | nil => rfl
    | cons c cs ih =>
      change (true :: c :: false :: bitEncode cs).length = 3 * (c :: cs).length
      simp only [List.length_cons, ih]
      omega
  have unpack (a s : List Bool) : splitField (pack (a,s)) = (a,s) := split_encoded a s
  refine ⟨pack,run,fast,?_⟩
  intro a s
  refine ⟨?_,?_,?_⟩
  · simp only [pack, List.length_append, List.length_cons, size]
    omega
  · intro t h
    have eq := congrArg splitField h
    rw [unpack, unpack] at eq
    exact congrArg Prod.snd eq
  · intro y
    simp only [run, unpack]
"""
code = header + library + app
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
    raise ValueError("Check forbidden tokens")
for folder in (root, upstream):
    dest = folder / "proofs" / (target + ".H2.lean")
    if dest.exists() and not dest.read_text(encoding="utf8").startswith(header):
        raise FileExistsError(dest)
    dest.write_bytes(code.encode("utf8"))
