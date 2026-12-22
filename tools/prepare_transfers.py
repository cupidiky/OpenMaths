"""Re-target existing upstream proofs only where the proposition bodies match."""
from pathlib import Path
import re
from shutil import copyfile

root = Path(__file__).resolve().parents[1]
source = root / ".oma-upstream"
stem = "ComplexityTheory.P_ne_NP."
outputs = root / "proofs"
outputs.mkdir(exist_ok=True)


def statement(node):
    route, hyp = node.split(".")
    content = (source / "reductions" / f"{stem}{route}.lean").read_text(encoding="utf-8")
    body = content.split(f"def {hyp} : Prop :=", 1)[1].split("\n\n", 1)[0]
    return " ".join(body.split())


def transfer(old, new):
    if statement(old) != statement(new):
        raise ValueError(f"Statement mismatch for {new}")
    original = (source / "proofs" / f"{stem}{old}.lean").read_text(encoding="utf-8")
    src, dst = old.split(".")[0], new.split(".")[0]
    module = "R_ComplexityTheory_P_ne_NP_"
    before = f"import OMAReductions.{module}{src}"
    after = f"import OMAReductions.{module}{dst}"
    old_target = f"theorem OMA.solution : OMA.{module}{old}"
    new_target = f"theorem OMA.solution : OMA.{module}{new}"
    if original.count(before) != 1 or original.count(old_target) != 1:
        raise ValueError(f"Inspect source for {old}")
    note = (f"-- Adapted to {stem}{new} from {stem}{old}.\n"
            "-- Source: lefttosolve2/open-math-agents commit 0ef96307bebb118f2886696a0620199afdf0c5dc.\n"
            "-- Only the import and solution type changed. Original attribution follows.")
    content = original.replace(before, after + "\n\n" + note).replace(old_target, new_target)
    if re.search(r"\b(sorry|axiom|admit|native_decide)\b", content):
        raise ValueError(f"Review source text for {new}")
    path = outputs / f"{stem}{new}.lean"
    upstream = source / "proofs" / path.name
    for dest in (path, upstream):
        if dest.exists() and dest.read_bytes() != content.encode("utf-8"):
            raise FileExistsError(dest)
    if not path.exists():
        path.write_bytes(content.encode("utf-8"))
    if not upstream.exists():
        copyfile(path, upstream)
    print(old, "->", new, "sources match")


transfer("R2.H1", "R18.H2")
transfer("R2.H1", "R12.H2")
transfer("R18.H3", "R12.H3")
transfer("R18.H1", "R15.H1")
