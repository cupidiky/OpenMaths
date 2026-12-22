"""Summarize local evidence for exactly the P versus NP tree, without running Lean."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
source = root / ".oma-upstream"
target = "ComplexityTheory.P_ne_NP"
revision = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
rows = []
observed = set()
local_candidates = {p.stem for p in (root / "proofs").glob("ComplexityTheory.P_ne_NP.*.lean")}
local_reductions = {p.stem for p in (root / "reductions").glob("ComplexityTheory.P_ne_NP.*.lean")}


def visit(parent):
    available = False
    for number in range(1, 51):
        name = f"{parent}.R{number}"
        path = source / "reductions" / (name + ".lean")
        if not path.is_file() or name in local_reductions:
            continue
        available = True
        content = path.read_text(encoding="utf-8")
        hypotheses = list(dict.fromkeys(re.findall(r"(?m)^\s*(?:def|abbrev)\s+(H\d+)\b", content)))
        if not hypotheses:
            raise ValueError(f"Inspect nonstandard declarations in {path}")
        groups = [[], [], []]
        for h in hypotheses:
            child = name + "." + h
            proof = source / "proofs" / (child + ".lean")
            subroutes = visit(child)
            if proof.is_file() and child not in local_candidates:
                observed.add(child)
                groups[0].append(f"[{h}](https://github.com/lefttosolve2/open-math-agents/blob/{revision}/proofs/{child}.lean)")
            else:
                groups[1 if subroutes else 2].append(h)
        rows.append((name[len(target)+1:], groups))
    return available


visit(target)
lines = [
    "## Appendix A. Reduction inventory",
    "",
    f"Snapshot [`{revision[:12]}`](https://github.com/lefttosolve2/open-math-agents/tree/{revision}). "
    "Each linked route contains the precise definitions of its children and the conditional main theorem. "
    "A row requires all its children. Sibling reductions of one goal are alternatives. "
    "The columns reflect file presence, without asserting acceptance or transitive closure. "
    "The index checks R1 through R50 at each node in the local problem checkout. "
    "It excludes local additions in both the proof and reduction directories.",
    "",
    f"Found {len(rows)} reductions and {len(observed)} direct proof files.",
    "",
    "| Reduction | Proof file present | Further reductions only | No local proof or reduction |",
    "| --- | --- | --- | --- |",
]
for name, groups in sorted(rows, key=lambda row: (row[0].count("."), list(map(int, re.findall(r"\d+", row[0]))))):
    label = f"[{name}](https://github.com/lefttosolve2/open-math-agents/blob/{revision}/reductions/{target}.{name}.lean)"
    lines.append("| " + " | ".join([label] + [", ".join(items) or "—" for items in groups]) + " |")
    print(name, *[",".join(re.findall(r"H\d+", " ".join(items))) if i else len(items) for i, items in enumerate(groups)])
lines += [
    "", "## Appendix B. Lean statements of the new machine lemmas", "",
    "The signatures below are transcribed from the source files, in declaration order. "
    "Each group uses the local notation and definitions of its linked proof. "
    "Library theorems credited to upstream authors are available in those files. "
    "The shared list primitives appear once under prefix pinning. "
    "A group is checked as part of its enclosing proof. See the work log for its checker result.",
]
for step, part, title in (
        ("R1.H2.R2.H2.R2.H3", "iteration", "Prefix iteration"),
        ("R1.H2.R2.H2.R2.H2", "pinning", "Prefix pinning"),
        ("R2.H3.R2.H3", "replay", "Streaming replay"),
        ("R2.H3.R2.H2", "embedding", "Verifier embedding"),
        ("R11.H2", "padding", "Exponential padding verifier")):
    path = f"proofs/{target}.{step}.lean"
    body = (root / path).read_text(encoding="utf8")
    app = (root / "tools" / (part + ".lean.inc")).read_text(encoding="utf8")
    headers = re.findall(r"^(?:private )?(?:theorem|lemma) .*?(?= :=(?: by)?\n| := by )", app,
                         flags=re.M | re.S)
    if part == "pinning":
        start = body.index("theorem isPolyTime_linearGrowth ")
        headers.insert(0, body[start:body.index(" := by", start)])
    if not headers or any(h not in body or "\n\n" in h for h in headers):
        raise ValueError(f"Review extracted headers for {step}")
    lines += ["", f"### {title} · [{step}]({path})", "", "```lean", "\n\n".join(headers), "```"]
lines += [
    "", "## Appendix C. Upstream statements on the streaming route", "",
    "These declarations come from the pinned upstream reductions. The hypotheses "
    "are definitions of propositions. Each main theorem takes proofs of all the "
    "listed hypotheses. The remainder of each proof is in the linked source.",
]
for route in ("R2", "R2.H3.R2"):
    rel = f"reductions/{target}.{route}.lean"
    parent = (source / rel).read_text(encoding="utf8")
    ns = parent.split("namespace ", 1)[1].splitlines()[0]
    sig = parent[parent.index("def H1 :"):parent.index(" := by", parent.index("theorem main :"))]
    url = f"https://github.com/lefttosolve2/open-math-agents/blob/{revision}/{rel}"
    lines += ["", f"### [{route}]({url})", "", f"Namespace `{ns}`", "", "```lean", sig, "```"]
book = root / "P_NE_NP_MANUSCRIPT.md"
prefix = book.read_text(encoding="utf-8").split("## Appendix A. Reduction inventory")[0].rstrip()
book.write_text(prefix + "\n\n" + "\n".join(lines) + "\n", encoding="utf-8")
