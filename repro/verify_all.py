#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast check of this folder: about 90 s of processor time, spread over the cores.
Python 3.12 or later, standard library only. Nothing is written here, so the folder may be read-only.

  python3 -I -B verify_all.py [--jobs N] [--out FILE]

Files      SHA256SUMS lists every file here and no other, and every hash is right.
Stages     The five verifiers run as they are, in exact integer and rational arithmetic. Each has to print, byte for byte, what it
           printed in the recorded runs on x86_64 and aarch64, with its own rejections of damaged certificates. The certificates of
           stages 1 to 4 are computed again and have to be the same bytes. The search over 901 lengths of stage 4 runs in slices.
Reader     A second reader, without code of the stages, takes the headline numbers out of the certificates and checks them. It also
           checks the optimum of the even Delsarte program at (18, 8), (25, 8) and (26, 8) by a primal and a dual solution.
Lean       Without running Lean: no dependency, no foreign import, no escape hatch, each of the 35 theorems once in the Audit.lean of
           its package, and the files are those of the recorded proofs.
Controls   Damaged copies are refused, each for the right reason: certificates (by the verifiers), lists of hashes, Lean files and the
           receipt of the proofs.

verify.py does more: the search program of stage 4 as it is and, with --with-lean, the proofs.
Exit status 0: everything holds. 1: a check failed. 2: damaged copy, or something is missing here."""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from typing import NamedTuple

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
LEAN = "4.37.0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = r"\b(?:sorry|admit|native_decide|bv_decide|unsafe|partial|implemented_by|extern|ofReduceBool|trustCompiler|set_option)\b|^\s*(?:private\s+|protected\s+)?axiom\b"


class Stage(NamedTuple):
    folder: str
    root: str          # root module of the Lean package
    theorems: int
    refuses: int       # damaged certificates that verify.py refuses in one run
    output: str        # SHA-256 of what verify.py printed in both recorded runs
    again: tuple       # writes cert.json again
    damage: tuple      # where to damage cert.json, how, and what verify.py has to say


STAGES = (
    Stage("01_even_shell_lift", "ShellLift", 5, 88, "8062cea2808774e0a92bbe2316f24b640e9e7f25b22781e5a2953b44beac811c", ("generate.py",),
          (("general", 0, "ub"), lambda v: str(Fraction(v) + 1), "ValueError: bound")),
    Stage("02_multilevel_hierarchy", "Shell", 8, 206, "88140cedb5c5f7e66d28d676622c74f88b4f1f8e532ae3964bfd32e7ea041740", ("verify.py", "--emit"),
          ((0, "rows", 4, -1), lambda v: str(Fraction(v) + 1), "ValueError: row")),
    Stage("03_shell_ceiling", "Core", 8, 467, "34e633e69c326733c42eaea006866e2b8be38011ea405d8c2622b743e1a015b0", ("verify.py", "--emit"),
          ((0, "rows", 1, 1, -2), lambda v: "0", "ValueError: coefficients")),
    Stage("04_two_way_incomparability", "Core", 7, 187, "068d85145629d463b8c7c70a1c966521e3eda4d0fc7df1e63acac29ae928da8b", ("verify.py", "--emit"),
          (("reverse", "sdp", "U"), lambda v: "0", "ValueError: canonical record")),
    Stage("05_shell_intersection_sdp", "Core", 7, 24, "9051fc0213e620c890d549a2c961cba6e026ecc44f5fca06bdb8507d84d8343c", (),
          (("25", "psd", "1", 0), lambda v: "-1", "ValueError: ('pivot', '1', 0, Fraction(-1, 1))")))
TIGHTER = (("25", "bounds", 4), lambda v: str(Fraction(v) - 1), "ValueError: stored intervals")  # stage 5 again: a better bound than the prices prove
SWEEP = "900 exact matches 991464 shifts, expected exceptions [536]"
SLICE = """
import json, sys
from math import isqrt
sys.path.insert(0, sys.argv[1])
import phase
count, shifts, bad = 0, 0, []
for n in range(200 + 2 * int(sys.argv[2]), 2001, 2 * int(sys.argv[3])):
    x = isqrt(3 * n - 8)
    exceptional = n % 20 == 16 and x % 4 == 0 and x * x == 3 * n - 8
    try: phase.verify(phase.make(n))
    except ValueError as e:
        if not exceptional or e.args[0] != ("terminal", 2): raise
        bad.append(n)
        continue
    phase.ck(not exceptional, "missing exception")
    count, shifts = count + 1, shifts + n + 1
print(json.dumps([count, shifts, bad]))
"""  # the loop of stages/04_two_way_incomparability/sweep.py for every k-th length


class Failed(Exception):
    """A check does not hold."""


class Missing(Exception):
    """The copy or a tool is not as needed. Says nothing about the package."""


def need(ok, why, kind=Failed):
    if not ok: raise kind(why)


def sha(data): return hashlib.sha256(data).hexdigest()


def load(path): return json.loads(path.read_text(encoding="utf-8"))


def floor(x): return x.numerator // x.denominator


# ---- files ---------------------------------------------------------------------------------------------------------------------

def intact(root=ROOT):
    """SHA256SUMS names every file here and no other, and all hashes are right. Returns the number of files."""
    need((root / "SHA256SUMS").is_file(), "SHA256SUMS is missing", Missing)
    listed = {}
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (\S.*)", line)
        need(m and m[2] not in listed, "bad line in SHA256SUMS: " + line[:100], Missing)
        listed[m[2]] = m[1]
    here = {p.relative_to(root).as_posix() for p in root.rglob("*") if not p.is_dir()} - {"SHA256SUMS"}
    need(here == set(listed), "files and SHA256SUMS differ: " + ", ".join(sorted(here ^ set(listed))[:5]), Missing)
    for name, digest in listed.items(): need(sha((root / name).read_bytes()) == digest, "changed file: " + name, Missing)
    return len(listed)


def private_copy(target, source=ROOT):
    """A copy with modes of its own; the original may be 0555 and 0444."""
    shutil.copytree(source, target, copy_function=shutil.copyfile, ignore=shutil.ignore_patterns("__pycache__", ".lake"))
    for p in [target, *target.rglob("*")]: p.chmod(0o700 if p.is_dir() else 0o600)
    return target


# ---- the five verifiers ----------------------------------------------------------------------------------------------------------

def python(args, folder, isolated=True):
    """A program of a stage, without site packages, bytecode and asserts. The verifiers raise errors and do not need asserts."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    return subprocess.run([sys.executable, *(["-I"] if isolated else []), "-B", "-S", "-O", *args], cwd=folder, env=env, capture_output=True)


def verifier(stage, root=ROOT):
    p = python(["verify.py"], root / "stages" / stage.folder)
    need(p.returncode == 0, f"{stage.folder}: {p.stderr.decode(errors='replace').strip()[-400:]}")
    need(sha(p.stdout) == stage.output, f"{stage.folder}: other output than in the recorded runs: {p.stdout.decode(errors='replace')[-400:]}")
    said = p.stdout.decode()
    need(re.search(rf"\b{stage.refuses} (?:reason-specific mutations rejected|rejected mutations|mutations|expected rejections|rejections)\b", said), stage.folder + ": number of rejections")
    return said


def same_certificate(stage, root=ROOT):
    folder = root / "stages" / stage.folder
    p = python(stage.again, folder)
    need(p.returncode == 0 and p.stdout == (folder / "cert.json").read_bytes(), stage.folder + ": the certificate computed again differs")


def sweep_slice(offset, stride, root=ROOT):
    p = python(["-c", SLICE, str(root / "stages/04_two_way_incomparability"), str(offset), str(stride)], root)
    need(p.returncode == 0, f"search, slice {offset}: {p.stderr.decode(errors='replace').strip()[-300:]}")
    return json.loads(p.stdout)


def refused(stage, damage, folder):
    """One damaged number in cert.json: verify.py has to stop, and for the expected reason."""
    path, change, reason = damage
    copy = private_copy(folder, ROOT / "stages" / stage.folder)
    data = load(copy / "cert.json")
    place = data
    for key in path[:-1]: place = place[key]
    before, place[path[-1]] = place[path[-1]], change(place[path[-1]])
    need(place[path[-1]] != before, "control does not apply: " + stage.folder, RuntimeError)
    (copy / "cert.json").write_text(json.dumps(data), encoding="utf-8")
    p = python(["verify.py"], copy)
    last = p.stderr.decode(errors="replace").strip().splitlines()[-1:]
    need(p.returncode != 0 and last == [reason], f"{stage.folder}: damaged {'/'.join(map(str, path))} not refused as expected: {last}")


# ---- a second reader of the certificates -------------------------------------------------------------------------------------------

def krawtchouk(n, j, i): return sum((-1) ** h * comb(i, h) * comb(n - i, j - h) for h in range(max(0, j - n + i), min(i, j) + 1))


def delsarte(root=ROOT):
    """A distance distribution reaches the stated optimum of the even Delsarte program, and nonnegative prices show that none is larger."""
    found = {}
    for case in load(root / "reference/delsarte_lp.json")["cases"].values():
        n, d, value = case["n"], case["d"], Fraction(case["optimum"])
        b, prices = ({int(k): Fraction(v) for k, v in case[name].items()} for name in ("distances", "prices"))
        need(all(d <= i <= n and i % 2 == 0 and v > 0 for i, v in b.items()) and 1 + sum(b.values()) == value, "Delsarte: distance distribution")
        need(all(comb(n, j) + sum(v * krawtchouk(n, j, i) for i, v in b.items()) >= 0 for j in range(1, n + 1)), "Delsarte: transform")
        need(all(1 <= j <= n and v >= 0 for j, v in prices.items()) and 1 + sum(v * comb(n, j) for j, v in prices.items()) == value, "Delsarte: prices")
        need(all(1 + sum(v * krawtchouk(n, j, i) for j, v in prices.items()) <= 0 for i in range(d, n + 1, 2)), "Delsarte: dual")
        found[n] = value
    need(set(found) == {18, 25, 26}, "Delsarte: cases")
    return found


def headlines(root=ROOT):
    """The statements of the README that are about single numbers. Reads the certificates only and uses no code of the stages."""
    c1, c2, c3, c4, c5 = (load(root / "stages" / s.folder / "cert.json") for s in STAGES)
    base = delsarte(root)
    # 1: at n = 50, V = 2^49, four programs one after the other; for d = 10 to 20 a gap above the written lower bound m! / (8 n^(m + 3/2))
    chain = [r["floor"] for r in c1["regress"] if r["n"] == 50]
    need(chain == [floor(Fraction(r["p"][0]) * 2**49) for r in c1["regress"] if r["n"] == 50] == [25402712554, 25402712554, 25391021637, 25206607496], "stage 1: n = 50")
    for g in c1["general"]:
        gap = Fraction(g["p"][0]) - Fraction(g["ub"])
        need(gap > 0 and (8 * gap * g["n"] ** (g["m"] + 1)) ** 2 * g["n"] > factorial(g["m"]) ** 2, "stage 1: gap")
    # 2: strictly smaller optima level by level, or equal from a stated level on
    levels = []
    for r in c2:
        rates = [Fraction(p["mass"][0]) for p in r["profiles"]]
        strict = [a > b for a, b in zip(rates, rates[1:])]
        need(all(a >= b for a, b in zip(rates, rates[1:])) and strict == sorted(strict, reverse=True), "stage 2: order")
        levels.append((2 * r["m"] + 2, r["n"], sum(strict), len(strict)))
    need([v[2:] for v in levels] == [(5, 5), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (2, 5), (8, 9)], "stage 2: levels")
    # 3: the last level against all shifts (d = 8) or against one more incidence row (d >= 10)
    eight = [(r["mode"], (r["n"] - 2) // 4 % 15, Fraction(r["profiles"]["new"]["mass"][0]) < Fraction(r["profiles"]["previous"]["mass"][0]), r["n"]) for r in c3 if r["m"] == 3]
    higher = [Fraction(r["profiles"]["new"]["mass"][0]) < Fraction(r["profiles"]["previous"]["mass"][0]) for r in c3 if r["m"] > 3]
    need(sorted((m, c) for m, c, *_ in eight) == sorted((m, c) for m in ("site", "slack") for c in range(15)) and sum(n + 1 for *_, n in eight) == 125010, "stage 3: lengths")
    need({c for m, c, less, _ in eight if m == "site" and not less} == {3, 8, 13, 14} and not any(less for m, _, less, _ in eight if m == "slack"), "stage 3: ties")
    need(len(higher) == 5 and all(higher), "stage 3: rows")
    # 4: n = 3p + r, d = 2p. S = 4p / (p - r). For p >= 5 four neighbours do not fit, so R = 4; for p = 4 the distribution of S is feasible for R, so R = S
    strip = [(v["d"] // 2, v["n"] - 3 * (v["d"] // 2), 1 + Fraction(v["b"])) for v in c4["strip"]]
    need(sorted((p, r) for p, r, _ in strip) == [(p, r) for p in range(4, 16) for r in range(p // 4 + 1)] and all(s == Fraction(4 * p, p - r) for p, r, s in strip), "stage 4: strip")
    smaller = sum(p >= 5 and s > 4 for p, _, s in strip)
    u = [Fraction(c4["reverse"][k]["U"]) for k in ("lp", "sdp")]
    need(smaller == 23 and u == [Fraction(896, 11), Fraction(1272727, 15625)] and u[0] - u[1] == Fraction(3, 171875) and floor(u[0]) == floor(u[1]) == 81, "stage 4: order")
    need(u[0] == base[18], "stage 4: at (18, 8) R is not the optimum of the even Delsarte program")
    need([(2 * v["m"] + 2, v["after"]["k"]) for v in c4["contact"]] == [(10, "lattice"), (12, "gcd"), (14, "gcd"), (14, "overlap"), (16, "old")], "stage 4: contacts")
    # 5: R, S from below and above, R and S together from below and above
    bounds = {}
    for n, expected in ((25, (6474, 5558, 5477, 5473)), (26, (10435, 9674, 9697, 9649))):
        r, s_low, s_high, j_low, j_high = map(Fraction, c5[str(n)]["bounds"])
        need(j_low <= j_high < min(r, s_low) and s_low <= s_high < base[n] and r < base[n], "stage 5: order")
        need(floor(s_low) == floor(s_high) and floor(j_low) == floor(j_high) and tuple(map(floor, (base[n], r, s_low, j_high))) == expected, "stage 5: floors")
        bounds[n] = expected
    return {"strip_R_smaller": smaller, "strip_equal": len(strip) - smaller, "floors": bounds, "levels": levels}


# ---- Lean, without running it ------------------------------------------------------------------------------------------------------

def code(path): return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S))


def theorems(path):
    """Full names of the theorems of a file."""
    names, space = [], []
    for line in code(path).splitlines():
        if m := re.match(r"\s*namespace\s+(\S+)", line): space.append(m[1])
        elif re.match(r"\s*end\s+\S+", line): space.pop()
        elif m := re.match(r"\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+(\S+)", line): names.append(".".join([*space, m[1]]))
    return names


def lean_sources(root=ROOT):
    """No dependency, no foreign import, no escape hatch, every theorem once in Audit.lean. Returns the names for each stage."""
    found = {}
    for s in STAGES:
        lean = root / "stages" / s.folder / "lean"
        need((lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + LEAN, s.folder + ": another Lean version")
        need(load(lean / "lake-manifest.json")["packages"] == [], s.folder + ": the package has dependencies")
        need({p.name for p in lean.iterdir()} == {s.root + ".lean", "Audit.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}, s.folder + ": files of the package")
        for name, allowed in ((s.root + ".lean", {"Init"}), ("Audit.lean", {s.root}), ("lakefile.lean", {"Lake"})):
            text = code(lean / name)
            hatch = re.search(FORBIDDEN, text, re.M)
            need(not hatch, f"{s.folder}: {hatch and hatch[0].strip()} in {name}")
            need(set(re.findall(r"^\s*import\s+(\S+)", text, re.M)) == allowed, f"{s.folder}: imports of {name}")
        names, audited = theorems(lean / (s.root + ".lean")), re.findall(r"^#print axioms (\S+)$", code(lean / "Audit.lean"), re.M)
        need(len(names) == len(set(names)) == s.theorems and sorted(audited) == sorted(names), s.folder + ": Audit.lean does not list every theorem once")
        found[s.folder] = names
    return found


def recorded_proofs(names, root=ROOT, receipt=None):
    """The receipt says PASS on both architectures, --fresh included, and is about these files and theorems."""
    r = receipt or load(root / "lean_verification_receipt.json")
    need((r["verdict"], r["disposition"], r["exit_code"], r["complete"]) == ("PASS", "VERIFIED", 0, True), "receipt: no PASS")
    need(not r["nonstandard_axioms"] and not r["forbidden_tokens_in_code"] and r["leanchecker_fresh_pass"] is True and {"x86_64", "aarch64"} <= set(r["leanchecker_fresh_isa"]), "receipt: axioms or --fresh")
    need([p["folder"] for p in r["packages"]] == ["stages/" + s.folder for s in STAGES], "receipt: packages")
    for s, p in zip(STAGES, r["packages"]):
        for fresh in (False, True):
            passed = {x["isa"] for x in p["runs"] if x["leanchecker"]["fresh"] == fresh and x["verdict"] == "PASS" and x["exit_code"] == 0 and x["theorems"] == s.theorems}
            need({"x86_64", "aarch64"} <= passed, f"receipt: {s.folder}, runs{' with --fresh' if fresh else ''}")
        need(sorted(p["axioms_by_theorem"]) == sorted(names[s.folder]) and all(set(a) <= AXIOMS for a in p["axioms_by_theorem"].values()), f"receipt: {s.folder}, axioms")
        lean = root / "stages" / s.folder / "lean"
        need(p["files_sha256"] == {f.name: sha(f.read_bytes()) for f in lean.iterdir()}, f"receipt: {s.folder}, other Lean files")
    return r


# ---- damaged copies ----------------------------------------------------------------------------------------------------------------

def replace(file, old, new):
    def change(root):
        text = (root / file).read_text(encoding="utf-8")
        need(text.count(old) == 1, "control does not apply: " + file, RuntimeError)
        (root / file).write_text(text.replace(old, new), encoding="utf-8")
    return change


def in_receipt(change):
    def edit(root):
        receipt = load(root / "lean_verification_receipt.json")
        change(receipt)
        (root / "lean_verification_receipt.json").write_text(json.dumps(receipt), encoding="utf-8")
    return edit


def lean_check(root): recorded_proofs(lean_sources(root), root)


LIFT, CEILING, WAY, BOTH = ("stages/" + STAGES[i].folder + "/lean/" for i in (0, 2, 3, 4))
DAMAGED = (  # what, how, check, what the check has to say
    ("a flipped digit in SHA256SUMS", lambda root: (root / "SHA256SUMS").write_text(re.sub(r"^.", lambda m: "0" if m[0] != "0" else "1", (root / "SHA256SUMS").read_text(), count=1)), intact, "changed file: "),
    ("a changed byte in a certificate", replace("stages/05_shell_intersection_sdp/cert.json", '"1015808/105"', '"1015807/105"'), intact, "changed file: stages/05_shell_intersection_sdp/cert.json"),
    ("a file that is not listed", lambda root: (root / "stages/extra.py").write_text(""), intact, "differ: stages/extra.py"),
    ("a missing file", lambda root: (root / "LICENSE").unlink(), intact, "differ: LICENSE"),
    ("a proof replaced by sorry", replace(CEILING + "Core.lean", "n-1-5*D ≥ 2 := by omega", "n-1-5*D ≥ 2 := sorry"), lean_check, "sorry in Core.lean"),
    ("an added axiom", replace(WAY + "Core.lean", "namespace Wave18\n", "namespace Wave18\naxiom trust : False\n"), lean_check, "axiom in Core.lean"),
    ("an import of a library", replace(BOTH + "Core.lean", "import Init\n", "import Init\nimport Mathlib\n"), lean_check, "imports of Core.lean"),
    ("a theorem that Audit.lean leaves out", replace(LIFT + "Audit.lean", "#print axioms ShellLift.mark\n", ""), lean_check, "Audit.lean does not list every theorem once"),
    ("a changed statement", replace(LIFT + "ShellLift.lean", "= 11690917 ∧", "= 11690918 ∧"), lean_check, "other Lean files"),
    ("a receipt that says FAIL", in_receipt(lambda r: r.update(verdict="FAIL")), lean_check, "receipt: no PASS"),
    ("a receipt with another axiom", in_receipt(lambda r: r["packages"][4]["axioms_by_theorem"]["Intersection.close"].append("trust")), lean_check, "receipt: 05_shell_intersection_sdp, axioms"),
    ("a receipt without --fresh on aarch64", in_receipt(lambda r: r.update(leanchecker_fresh_isa=["x86_64"])), lean_check, "receipt: axioms or --fresh"),
)


def damaged_copies(work):
    copy = work / "copy"
    for what, change, check, reason in DAMAGED:
        private_copy(copy)
        change(copy)
        try: check(copy)
        except (Failed, Missing) as e: need(reason in str(e), f"{what}: refused for another reason: {e}")
        else: raise Failed("not refused: " + what)
        shutil.rmtree(copy)
    return len(DAMAGED)


# ---- everything --------------------------------------------------------------------------------------------------------------------

def check(work, jobs, whole_sweep=False):
    """All checks above. Returns what was found; with `whole_sweep` the search program of stage 4 runs as it is."""
    files = intact()
    names = lean_sources()
    recorded_proofs(names)
    facts = headlines()
    slices = max(2, jobs - 5)
    with ThreadPoolExecutor(jobs) as pool:  # each task is a process of its own; the long ones first
        runs = {s.folder: pool.submit(verifier, s) for s in sorted(STAGES, key=lambda s: s.folder[:2] not in ("01", "05", "03"))}
        if whole_sweep: search = [pool.submit(python, ["sweep.py"], ROOT / "stages/04_two_way_incomparability", False)]
        else: search = [pool.submit(sweep_slice, k, slices) for k in range(slices)]
        others = [pool.submit(refused, STAGES[4], TIGHTER, work / "tighter"), *(pool.submit(same_certificate, s) for s in STAGES if s.again),
                  *(pool.submit(refused, s, s.damage, work / s.folder) for s in STAGES), pool.submit(damaged_copies, work)]
        said = {folder: run.result().splitlines() for folder, run in runs.items()}
        copies = [o.result() for o in others][-1]
        if whole_sweep:
            p = search[0].result()
            need(p.returncode == 0 and p.stdout.decode().strip() == SWEEP, "search over 901 lengths: " + (p.stdout + p.stderr).decode(errors="replace")[-300:])
        else:
            parts = [s.result() for s in search]
            total = [sum(p[0] for p in parts), sum(p[1] for p in parts), sorted(n for p in parts for n in p[2])]
            need("{} exact matches {} shifts, expected exceptions {}".format(*total) == SWEEP, f"search over 901 lengths: {total}")
    refusals = sum(s.refuses for s in STAGES)
    return {"files": files, "theorems": sum(map(len, names.values())), "facts": facts, "output": {s.folder: said[s.folder] for s in STAGES}, "sweep": SWEEP,
            "refused_by_the_verifiers": refusals, "damaged_certificates": len(STAGES) + 1, "damaged_copies": copies}


def lines(found):
    f = found["facts"]
    return [
        f"{found['files']} files as listed in SHA256SUMS",
        f"5 of 5 verifiers print what they printed in the recorded runs on x86_64 and aarch64; they refuse {found['refused_by_the_verifiers']} damaged certificates",
        "4 of 4 certificates (stages 1 to 4) computed again, byte for byte the same",
        "901 even lengths from 200 to 2000: " + found["sweep"],
        "at (25, 8) and (26, 8): Delsarte, R, S, and R with S: " + "; ".join(", ".join(f"{v:,}" for v in row) for row in f["floors"].values()) + " after rounding down",
        f"strip of 36 points: R smaller than S at {f['strip_R_smaller']}, equal at {f['strip_equal']}; at (18, 8) S is smaller than R by at least 3/171,875, and R is the even Delsarte optimum 896/11",
        f"{found['theorems']} of 35 theorems are in Audit.lean and the Lean files are those of the recorded proofs",
        f"{found['damaged_certificates']} damaged certificates refused by the verifiers and {found['damaged_copies']} damaged copies refused, each for the right reason"]


def run(title, work_on, out=None):
    """Runs `work_on` in a temporary directory, prints the report and returns the exit status."""
    start, report = time.monotonic(), {"isa": platform.machine(), "python": platform.python_version()}
    try:
        with tempfile.TemporaryDirectory(prefix="shell-verify-") as tmp: said = work_on(Path(tmp).resolve(), report)
        status, verdict = 0, "PASS"
    except Failed as e: status, verdict, said = 1, "FAIL", [str(e)]
    except Missing as e: status, verdict, said = 2, "ERROR", [str(e)]
    report |= {"date": time.strftime("%Y-%m-%d", time.gmtime()), "verdict": verdict, "exit_code": status, "wall_s": round(time.monotonic() - start, 1), "said": said}
    print(f"{verdict} {title} ({report['isa']}, {report['wall_s']} s)", *said, sep="\n  ")
    if out: out.write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return status


def cores(): return len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=max(2, min(12, cores())), metavar="N", help="processes at the same time (default: cores, at most 12)")
    ap.add_argument("--out", type=Path, metavar="FILE", help="write what was found as JSON")
    a = ap.parse_args()
    if sys.version_info < (3, 12): ap.exit(2, "ERROR Python 3.12 or later is needed\n")
    def everything(work, report):
        report["found"] = check(work, max(1, a.jobs))
        return lines(report["found"])
    return run("verify_all", everything, a.out)


if __name__ == "__main__":
    sys.exit(main())
