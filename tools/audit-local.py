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
current = "--current" in sys.argv
up = root / (".local/current" if current else ".oma-upstream")
checks = root / ("checks/41d1bcab" if current else "checks")
history = root / "history/counting-r1"
prefix = "ComplexityTheory.P_ne_NP."
pinned = "0ef96307bebb118f2886696a0620199afdf0c5dc"
if current:
    pinned = "41d1bcab644d6c4e55896fe5f5b63046b409dfcb"
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b")
files = {p.stem[len(prefix):]: p.relative_to(root).as_posix()
         for group in ("proofs", "reductions")
         for p in (root / group).glob(prefix + "*.lean")}
originals = {name: ("proofs/" if name.rsplit(".", 1)[-1].startswith("H") else "reductions/")
             + prefix + name + ".lean" for name in ("R2", "R2.H1", "R2.H2", "R2.H3.R2")}
if current:
    # R5 is independent of the R4 migration. Only explicitly named checks
    # select its files. The default and --paired scopes are set below.
    files = {s: f for s, f in files.items()
             if s.startswith("R2.H3.R2.H1.R4")
             or s in {"R2.H3.R2.H1.R5", "R2.H3.R2.H1.R5.H2"}}
    for name in ("R2.H3.R2.H2", "R2.H3.R2.H3", "R2.H3.R2.H1.R1",
                 "R2.H3.R2.H1.R1.H1", "R2.H3.R2.H1.R1.H2"):
        folder = "proofs" if name.split(".")[-1].startswith("H") else "reductions"
        originals[name] = f"{folder}/{prefix}{name}.lean"
else:
    files = {s: f for s, f in files.items() if not s.startswith("R2.H3.R2.H1.R4")}
    for group in ("proofs", "reductions"):
        for p in (history / group).glob(prefix + "*.lean"):
            files[p.stem[len(prefix):]] = p.relative_to(history).as_posix()


def local_path(rel):
    if not current and (history / rel).exists():
        return history / rel
    return root / rel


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
            require((up / rel).read_bytes() == local_path(rel).read_bytes(), f"changed local parent {parent}")
            saved = (checks / f"{name}.sha256").read_text().split()[0]
            require(sha256(local_path(rel).read_bytes()).hexdigest().lower() == saved.lower(),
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
        require(src == local_path(rel).read_bytes(), "mismatched checker copy")
    require(not forbidden.search(src.decode("utf-8")), "forbidden token in source")
    report = json.loads((reports / f"{step}.json").read_text(encoding="utf-8"))
    checksum = sha256(src).hexdigest().upper()
    saved = (reports / f"{step}.sha256").read_text().strip()
    path = up.relative_to(root).as_posix() + "/" + rel if upstream else rel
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
        routes = {"": "R2", "R2.H3": "R2.H3.R2"}
        if current:
            routes["R2.H3.R2.H1"] = "R2.H3.R2.H1.R4"
        route = routes.get(goal, goal + ".R1")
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
    parser.add_argument("--current", action="store_true", help="audit the migrated counting route at 41d1bcab")
    parser.add_argument("--paired", action="store_true",
                        help="include the seven stopping-prefix, cover and paired-row files with --current")
    parser.add_argument("--with-upstream", action="store_true", help="also verify the pinned upstream files")
    parser.add_argument("steps", nargs="*")
    args = parser.parse_args()
    if args.paired and (not args.current or args.steps):
        parser.error("--paired requires --current without individual steps")
    if args.current:
        revision = subprocess.check_output(["git", "-C", str(up), "rev-parse", "HEAD"], text=True).strip()
        require(revision == pinned, "wrong checker revision")
        subprocess.run(["git", "-C", str(up), "diff", "--quiet", pinned, "--",
                        "tools", "data", "reductions", "proofs"], check=True)
        catalog = json.loads((up / "data/catalog.json").read_bytes())
        fc = root / ".oma-upstream/.oma/formal-conjectures"
        dep = subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"], text=True).strip()
        require(dep == catalog["meta"]["upstreamCommit"], "wrong formal-conjectures revision")
        mapping = json.loads((root / "research" / pinned[:8] / "counting-map.json").read_bytes())
        # Preserve the separate 16-file audit even when more local branches are in progress.
        migrated = {Path(row["path"]).stem[len(prefix):] for row in mapping}
        require(len(mapping) == len(migrated) == 16 and {row["path"] for row in mapping} <= set(files.values()),
                "current file list differs from the migrated route")
        if not args.steps:
            scope = set(migrated)
            if args.paired:
                stop = "R2.H3.R2.H1.R4" + ".H1.R1" * 7
                cover = stop + ".H1.R1"
                pair = cover + ".H1.R1"
                scope.update([stop, stop + ".H2", cover, cover + ".H2", cover + ".H3",
                              pair, pair + ".H2"])
                require(len(scope) == 23 and scope <= set(files), "missing paired-row route files")
            files = {name: files[name] for name in sorted(scope)}
        for row in mapping:
            for path in (root, up):
                require(sha256((path / row["path"]).read_bytes()).hexdigest() == row["sha256"],
                        "changed migrated source " + row["path"])
            require(sha256((history / row["source"]).read_bytes()).hexdigest() == row["original_sha256"],
                    "changed historical source " + row["source"])
        print(f"Verified 16 source pairs, checker {revision}, formal-conjectures {dep}")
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
    if current and not args.steps and passed == len(selected):
        reductions = {step: records[step] for step in files if records[step]["type"] == "reduction"}
        proved = {step for step in files if records[step]["type"] == "step"}
        expected = (10, 13) if args.paired else (7, 9)
        require((len(reductions), len(proved)) == expected, "unexpected R4 shape")
        goals = {step.rsplit(".", 1)[0] for step in reductions}
        children = {step + ".H" + str(i+1) for step, report in reductions.items()
                    for i in range(len(report["hypotheses"]))}
        require(goals - children == {"R2.H3.R2.H1"} and proved <= children,
                "disconnected R4 inputs")
        missing = children - goals - proved
        depth = 9 if args.paired else 6
        require(missing == {"R2.H3.R2.H1.R4" + ".H1.R1" * depth + ".H1"}, "unexpected R4 premises")
        print("Remaining premise of the audited R4 route:", prefix + next(iter(missing)))
    if args.with_upstream and not args.steps and passed == len(selected):
        trace_r2(records)
    sys.exit(0 if selected and passed == len(selected) else 1)
