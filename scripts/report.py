#!/usr/bin/env python3
"""Summarise results/build.log into results/summary.md and results/summary.csv."""
import csv, os, re, sys
sys.stdout.reconfigure(encoding="utf-8")
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
os.chdir(ROOT)
rc_build, rc_audit, rc_num = (int(v) for v in sys.argv[1:4])
only = sys.argv[4:]
read = lambda p: open(p, encoding="utf-8", errors="replace").read()

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
modules = re.findall(r'^\s*"(KQ\w+)",', read("lakefile.toml"), re.M)
log = read("results/build.log")
built = {m: t or "" for m, t in re.findall(r"(?:Built|Replayed) (KQ\w+)(?: \(([^)]*)\))?", log)}
errors = re.findall(r"^error: (?:\./+)?(KQ\w+)\.lean.*$", log, re.M)
flat = re.sub(r"\s+", " ", log)
axioms = dict(re.findall(r"'([^' ]+'*)' depends on axioms: \[([^\]]*)\]", flat))
axioms.update({n: "" for n in re.findall(r"'([^' ]+'*)' does not depend on any axioms", flat)})

rows, bad = [], 0
for m in modules:
    src = re.sub(r"/-.*?-/", "", read(m + ".lean"), flags=re.S)
    asked = re.findall(r"^#print axioms (\S+)", src, re.M)
    got = [n for n in asked if any(k == n or k.endswith("." + n) for k in axioms)]
    state = "ERROR" if m in errors else "OK" if m in built else "not built"
    if state == "ERROR" or (state != "OK" and not only): bad += 1
    if state == "OK" and len(got) < len(asked): state, bad = "OK (missing axiom report)", bad + 1
    rows.append((m, state, built.get(m, ""), f"{len(got)}/{len(asked)}"))
extra = {n: a for n, a in axioms.items() if set(filter(None, re.split(r",\s*", a))) - STANDARD}

with open("results/summary.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, lineterminator='\n'); w.writerow(["file", "status", "time", "theorems_reported"]); w.writerows(rows)
passed = bad == 0 and not extra and rc_build == rc_audit == rc_num == 0
head = [f"Files compiled : {sum(r[1].startswith('OK') for r in rows)}/{len(rows)}",
        f"Main theorems  : {len(axioms)} reported, {len(extra)} using non-standard axioms",
        f"Audit          : {'pass' if rc_audit == 0 else 'FAIL'}",
        f"Beta numerics  : {'pass' if rc_num == 0 else 'FAIL'}",
        f"RESULT         : {'ALL PASSED' if passed else 'FAILED - see results/build.log'}"]
with open("results/summary.md", "w", encoding="utf-8") as f:
    f.write("```\n" + "\n".join(head) + "\n```\n\n| File | Status | Time | Main theorems |\n|---|---|---|---|\n")
    f.writelines("| " + " | ".join(r) + " |\n" for r in rows)
for r in rows: print(f"{r[0]:<36}{r[1]:<12}{r[2]:<9}{r[3]}")
for n, a in extra.items(): print("NON-STANDARD AXIOMS:", n, a)
print("\n" + "\n".join(head))
sys.exit(0 if passed else 1)
