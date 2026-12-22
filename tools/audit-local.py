"""Verify the saved checker evidence against both copies of every local candidate.

This does not run Lean and cannot issue a new verdict. Exit nonzero on missing,
pending or inconsistent reports. With no arguments, inspect all local candidates.
"""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
up = root / ".oma-upstream"
checks = root / "checks"
prefix = "ComplexityTheory.P_ne_NP."
pinned = "0ef96307bebb118f2886696a0620199afdf0c5dc"
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b")
files = {p.stem[len(prefix):]: p.relative_to(root).as_posix()
         for group in ("proofs", "reductions")
         for p in (root / group).glob(prefix + "*.lean")}
originals = {name: ("proofs/" if name.rsplit(".", 1)[-1].startswith("H") else "reductions/")
             + prefix + name + ".lean" for name in ("R2", "R2.H1", "R2.H2", "R2.H3.R2")}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_dependencies(log, name):
    """Lean can wrap a long #print axioms result after either comma."""
    parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]+\r?$", log)
    require(len(parts) == 2, "missing or ambiguous audit marker")
    expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(" ".join(parts[1].split()) == expected and "sorryAx" not in log,
            "unexpected dependency audit")


def compare_imports(parent):
    while parent.startswith(prefix):
        rel = f"reductions/{parent}.lean"
        name = parent[len(prefix):]
        if name in files:
            require((up / rel).read_bytes() == (root / rel).read_bytes(), f"changed local parent {parent}")
            saved = (checks / f"{name}.sha256").read_text().split()[0]
            require(sha256((root / rel).read_bytes()).hexdigest().lower() == saved.lower(),
                    f"stale parent report {parent}")
            prior = json.loads((checks / f"{name}.json").read_text(encoding="utf-8"))
            require(prior["verdict"] == "accepted" and prior["problem"] == parent,
                    f"unverified local parent {parent}")
        else:
            expected = subprocess.check_output(["git", "-C", str(up), "show", pinned + ":" + rel])
            require((up / rel).read_bytes().replace(b"\r\n", b"\n") == expected.replace(b"\r\n", b"\n"),
                    f"parent differs from pinned checkout {parent}")
        parent = parent.rsplit(".", 2)[0]


def audit(step):
    upstream = step in originals
    rel = originals[step] if upstream else files[step]
    src = (up / rel).read_bytes()
    reports = checks / "upstream" if upstream else checks
    if upstream:
        saved_src = subprocess.check_output(["git", "-C", str(up), "show", pinned + ":" + rel])
        require(src.replace(b"\r\n", b"\n") == saved_src.replace(b"\r\n", b"\n"),
                "upstream source differs from Git")
    else:
        require(src == (root / rel).read_bytes(), "mismatched checker copy")
    require(not forbidden.search(src.decode("utf-8")), "forbidden token in source")
    report = json.loads((reports / f"{step}.json").read_text(encoding="utf-8"))
    checksum = sha256(src).hexdigest().upper()
    saved = (reports / f"{step}.sha256").read_text().strip()
    path = ".oma-upstream/" + rel if upstream else rel
    require(saved == checksum + "  " + path, "saved hash or path differs")
    pid = prefix + step
    reduction = rel.startswith("reductions/")
    parent_goal = pid.rsplit(".", 1)[0] if reduction else pid
    parent, hyp = parent_goal.rsplit(".", 1)
    name = "OMA.R_" + pid.replace(".", "_") + ".main" if reduction else "OMA.solution"
    want = {"file": rel, "problem": pid, "type": "reduction" if reduction else "step",
            "target": "OMA.R_" + parent.replace(".", "_") + "." + hyp,
            "imports": "OMAReductions.R_" + parent.replace(".", "_"),
            "theorem": name, "polarity": "proof", "verdict": "accepted", "ok": True, "errors": []}
    if parent_goal == prefix[:-1]:
        want.update(target="type_of% @ComplexityTheory.P_ne_NP", imports="FormalConjectures.Millennium.PvsNP")
    for key, value in want.items():
        require(report.get(key) == value, f"{key} = {report.get(key)!r}, expected {value!r}")
    log = report["log"]
    require("OMA guard: ok" in log.splitlines(), "no guard approval")
    check_dependencies(log, name)
    compare_imports(parent)
    warnings = log.count('warning:')
    print(f"{step} accepted, guard ok, matched dependencies and SHA-256, {warnings} warning" +
          ("" if warnings == 1 else "s"))
    return report


def trace_r2(records):
    """Follow only the selected implications and list all uncovered leaves."""
    leaves = []

    def visit(goal):
        if goal in records and records[goal]["type"] == "step":
            return
        route = {"": "R2", "R2.H3": "R2.H3.R2"}.get(goal, goal + ".R1")
        if route not in records:
            leaves.append(goal)
            return
        require(records[route]["type"] == "reduction", f"expected reduction at {route}")
        hs = records[route]["hypotheses"]
        require(2 <= len(hs) <= 4, f"unexpected arity at {route}")
        for i in range(1, len(hs) + 1):
            visit(route + ".H" + str(i))

    visit("")
    for leaf in leaves:
        print("Open on selected R2 route:", prefix + leaf if leaf else prefix[:-1])
    print("This traces conditional dependencies. It does not compile a root proof.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-upstream", action="store_true", help="also verify the four pinned R2 files")
    parser.add_argument("steps", nargs="*")
    args = parser.parse_args()
    selected = list(dict.fromkeys(args.steps or sorted(files)))
    if args.with_upstream:
        selected = list(dict.fromkeys(selected + list(originals)))
    records = {}
    passed = 0
    for step in selected:
        try:
            records[step] = audit(step)
        except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as exc:
            print(f"{step} incomplete or inconsistent: {exc}")
        else:
            passed += 1
    print(f"{passed}/{len(selected)} saved results verified")
    if args.with_upstream and not args.steps and passed == len(selected):
        trace_r2(records)
    sys.exit(0 if selected and passed == len(selected) else 1)
