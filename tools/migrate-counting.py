"""Migrate only the first counting ID. Run --archive after historical checks stop."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
current = root / ".local/current"
pin = "41d1bcab644d6c4e55896fe5f5b63046b409dfcb"
archive = root / "history/counting-r1"
old = "ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1"
new = old[:-1] + "4"
base = root / "research/41d1bcab"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--archive", action="store_true")
args = parser.parse_args()


def guard(ok, msg):
    if not ok:
        raise ValueError(msg)


def exact(dest, content):
    if dest.exists():
        guard(dest.read_bytes() == content, f"different contents at {dest}")
    else:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as file:
            file.write(content)


def convert(data, a, b):
    for x, y in ((a, b), (a.replace(".", "_"), b.replace(".", "_"))):
        data = re.sub(re.escape(x) + r"(?![0-9])", y, data)
    return data


def git(*args):
    return subprocess.check_output(["git", "-C", str(current), *args], text=True).strip()


guard(git("rev-parse", "HEAD") == pin, "check public pin first")
public = set(git("ls-tree", "-r", "--name-only", pin, "--", "proofs/", "reductions/").splitlines())
guard("reductions/" + old + ".lean" in public, "missing public R1")
guard(not any("/" + new + "." in p for p in public), "R4 occupied")
local = set(p.relative_to(folder) for folder in (root, archive) for d in ("proofs", "reductions")
            for p in (folder/d).glob(old + ".*lean"))
guard(len(local) == 16, "expected 7 reductions and 9 proof files")
plan = []
for rel in sorted(local):
    orig = root/rel if (root/rel).exists() else archive/rel
    guard(orig.resolve().is_relative_to(root), str(orig))
    data = orig.read_bytes()
    if orig == root/rel:
        guard(data == (root/".oma-upstream"/rel).read_bytes(), f"old checker mismatch at {rel}")
    else:
        recorded = json.loads((base/"counting-map.json").read_bytes())
        guard(any(x["source"] == rel.as_posix() and x["original_sha256"] == sha256(data).hexdigest()
                  for x in recorded), f"archived source mismatch at {rel}")
    newrel = rel.with_name(rel.name.replace(old, new, 1))
    text = convert(data.decode(), old, new)
    guard(convert(text, new, old).encode() == data, f"round trip failed {rel}")
    guard(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", text), str(rel))
    pid = newrel.stem
    reduction = rel.parts[0] == "reductions"
    goal = pid.rsplit(".", 1)[0] if reduction else pid
    parent, h = goal.rsplit(".", 1)
    module = "R_" + parent.replace(".", "_")
    target = "OMA." + module + "." + h
    guard("import OMAReductions." + module + "\n" in text.replace("\r\n", "\n"), str(rel))
    guard(target in text, "wrong target " + target)
    if reduction:
        guard("namespace OMA.R_" + pid.replace(".", "_") in text, "wrong namespace")
    else:
        guard(re.search(r"theorem\s+OMA.solution\s*:\s*" + re.escape(target) + r"\s*:=", text), str(rel))
    plan.append((rel, data, newrel, text.encode()))
records = []
for rel, data, newrel, migrated in plan:
    for dest in [root/newrel, current/newrel]:
        exact(dest, migrated)
    records.append(dict(source=rel.as_posix(), original_sha256=sha256(data).hexdigest(),
                        path=newrel.as_posix(), sha256=sha256(migrated).hexdigest()))
exact(base/"counting-map.json", (json.dumps(records, indent=2) + "\n").encode())
if args.archive:
    for rel, data, _, _ in plan:
        src, dest = root/rel, archive/rel
        guard(dest.resolve().is_relative_to(archive.resolve()), str(dest))
        if src.exists():
            guard(src.read_bytes() == data and not dest.exists(), str(rel))
            dest.parent.mkdir(parents=True, exist_ok=True)
            src.rename(dest)
        guard(dest.read_bytes() == data, str(dest))
print("Checked 16 reversible source mappings and corresponding checker copies.")
