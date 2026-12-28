#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Complete check of this folder. No network. Python 3.12 or later, standard library only, and Lean 4.37.0 for the proofs.

  python3 -B verify.py                                everything that verify_all.py checks, but the search program of
                                                      stage 4 runs as it is, in one process
  python3 -B verify.py --with-lean                    the same and all proofs, with the Lean 4.37.0 that `lean` on PATH
                                                      belongs to
  python3 -B verify.py --with-lean --toolchain DIR    the same with the toolchain in DIR, the folder that has bin/lean

With elan, `lean` picks the version in lean-toolchain. It stays offline if leanprover/lean4:v4.37.0 is installed
already (`elan toolchain install leanprover/lean4:v4.37.0`, once, with a network); otherwise use --toolchain.

Lean       For each of the five packages, on a copy in a temporary directory: the package builds without a warning; every theorem
           depends on the axioms that the receipt lists and on no others; a false variant of one statement, shown to be false by
           numbers first, stops the build, and the unchanged statement, proved from the original theorem, passes;
           `leanchecker -v --fresh Audit` lets the kernel check every declaration again, those of Init included. If the programs
           leanexport and nanoda_bin are there, nanoda, a second kernel written in Rust, checks the theorems too.

Nothing is written here, so the folder may be read-only.
Exit status 0: everything holds. 1: a check failed. 2: damaged copy, or something is missing here."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))  # python -I leaves it out
import verify_all as v  # noqa: E402

need = v.need
INIT = "b169f478e14243e0acc14d96a55f381b4b7627a1ee1d30266666311c75602c5c"  # object files of Init in the recorded runs, on x86_64 and aarch64


def audit50(): return 25402712554 - 25391021637 != 11690918


def mixed(p, deg, cap, touches, R, used):
    return 0 < p and p * (deg + touches) <= p * cap + R + used and R + used <= p and not deg + touches <= cap


def overlap(count, residual, multiples):
    return count % 2 == 1 and 0 <= residual and (residual - 2 * count - 4 * multiples) % 4 == 0 and not 3 <= residual


def separate(a, b, c, d, e, f, scale):
    second = 153 * scale - 7 * a - 7 * b + 9 * c + 41 * d + 89 * e + 153 * f
    return (min(b, e, f) >= 0 <= second and 0 <= 18 * scale + 2 * a - 2 * b - 6 * c - 10 * d - 14 * e - 18 * f and 0 <= 816 * scale - 16 * a + 16 * b + 16 * c - 80 * d - 336 * e - 816 * f
            and 24 * d <= 524288 * second + 40320 * b and not 15625 * (scale + a + b + c + d + e + f) <= 1272726 * scale)


def integer_cut(D, e, C, M, U): return e < D and (D - e) * M <= C - e and C - e < (D - e) * (U + 1) and not M + 1 <= U


FALSE = {  # stage folder: theorem, old text, false text, test, numbers that satisfy the hypotheses and break the new conclusion
    "01_even_shell_lift": ("audit50", "25391021637 = 11690917 ∧", "25391021637 = 11690918 ∧", audit50, ()),
    "02_multilevel_hierarchy": ("mixed", "(room : R + used < p)", "(room : R + used ≤ p)", mixed, (5, 1, 1, 1, 1, 4)),
    "03_shell_ceiling": ("overlap", "2 ≤ residual := by omega", "3 ≤ residual := by omega", overlap, (1, 2, 0)),
    "04_two_way_incomparability": ("separate", "15625*total ≤ 1272727*scale := by omega", "15625*total ≤ 1272726*scale := by omega", separate, (28442597, 0, 9175030, 1048576, 0, 0, 480597)),
    "05_shell_intersection_sdp": ("integerCut", ": M ≤ U := by", ": M + 1 ≤ U := by", integer_cut, (2, 0, 4, 2, 2)),
}


def toolchain(given):
    """The bin directory of Lean 4.37.0."""
    if not given:
        need(shutil.which("lean"), "no `lean` on PATH; install Lean " + v.LEAN + " or name its folder with --toolchain", v.Missing)
        given = subprocess.run(["lean", "--print-prefix"], cwd=v.ROOT / "stages/01_even_shell_lift/lean", capture_output=True, text=True).stdout.strip()
    folder = Path(given).expanduser().resolve()
    folder = folder if (folder / "lean").is_file() else folder / "bin"
    need(all((folder / t).is_file() for t in ("lean", "lake", "leanchecker")), f"no lean, lake and leanchecker in {folder}", v.Missing)
    version = subprocess.run([folder / "lean", "--version"], capture_output=True, text=True).stdout
    need(f"version {v.LEAN}," in version, f"Lean {v.LEAN} is needed, found: {version.strip()}", v.Missing)
    return folder


def init_files(lean):
    """One hash over all object files of Init, as in the recorded runs."""
    lib, h = lean.parent / "lib/lean", hashlib.sha256()
    for p in [*sorted(lib.glob("Init*")), *sorted((lib / "Init").rglob("*.olean*"))]:
        if p.is_file(): h.update(p.relative_to(lean.parent).as_posix().encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def restated(source, name, space):
    """The statement of a theorem once more, proved from the theorem itself. It has to pass where the false variant fails."""
    start = re.search(rf"^theorem {name}\b", source, re.M).end()
    depth, colon, groups, at = 0, None, [], start
    while not (depth == 0 and source.startswith(":=", at)):
        if source[at] in "([{":
            depth += 1
            if depth == 1: groups.append(at)
        elif source[at] in ")]}": depth -= 1
        elif source[at] == ":" and depth == 0 and colon is None: colon = at
        at += 1
    names = [n for g in groups if g < colon for n in source[g + 1:source.index(":", g)].split()]
    return f"\ntheorem {space}.{name}_again{source[start:colon]}:{source[colon + 1:at]}:= {space}.{name} {' '.join(names)}\n"


def package(stage, lean, receipt, work):
    """All checks of one Lean package. Returns what was found, with times."""
    names = v.theorems(v.ROOT / "stages" / stage.folder / "lean" / (stage.root + ".lean"))
    pkg = v.private_copy(work / stage.folder, v.ROOT / "stages" / stage.folder / "lean")
    path = os.pathsep.join([str(lean), os.environ.get("PATH", "")])
    env = {k: x for k, x in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))} | {"PATH": path, "LEAN_NUM_THREADS": "1", "NO_COLOR": "1"}
    seconds = {}

    def run(what, command, folder=pkg, **more):
        start = time.monotonic()
        p = subprocess.run([str(c) for c in command], cwd=folder, env=env | more, capture_output=True, text=True)
        seconds[what] = round(time.monotonic() - start, 1)
        return p

    def said(p): return (p.stdout + p.stderr).strip()[-600:]

    p = run("build", [lean / "lake", "--wfail", "build", stage.root, "Audit"])
    need(p.returncode == 0, f"{stage.folder}: the package does not build without warnings: {said(p)}")
    p = run("axioms", [lean / "lake", "env", "lean", "Audit.lean"])
    axioms = {m[1]: sorted(a.strip() for a in (m[2] or "").split(",") if a.strip()) for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", p.stdout + p.stderr)}
    need(p.returncode == 0 and axioms == receipt["axioms_by_theorem"] and sorted(axioms) == sorted(names) and all(set(a) <= v.AXIOMS for a in axioms.values()), f"{stage.folder}: axioms: {said(p)}")

    theorem, old, new, false, numbers = FALSE[stage.folder]
    need(false(*numbers), f"{stage.folder}: the numbers do not refute the false statement", RuntimeError)
    file, space = stage.root + ".lean", names[0].rsplit(".", 1)[0]
    for what, change, passes in (("false statement", lambda text: text.replace(old, new), False), ("true statement", lambda text: text + restated(text, theorem, space), True)):
        copy = v.private_copy(work / f"{stage.folder}-{what.split()[0]}", v.ROOT / "stages" / stage.folder / "lean")
        source = (copy / file).read_text(encoding="utf-8")
        need(source.count(old) == 1 and change(source) != source, f"{stage.folder}: control does not apply", RuntimeError)
        (copy / file).write_text(change(source), encoding="utf-8")
        p = run(what, [lean / "lake", "--wfail", "build", stage.root], copy)
        if passes: need(p.returncode == 0, f"{stage.folder}: {theorem}, proved from the original, does not pass: {said(p)}")
        else: need(p.returncode != 0 and re.search(rf"error: {re.escape(file)}:\d+:\d+", p.stdout + p.stderr), f"{stage.folder}: the false variant of {theorem} is not refused in {file}: {said(p)}")

    p = run("leanchecker --fresh", [lean / "lake", "env", "leanchecker", "-v", "--fresh", "Audit"])
    need(p.returncode == 0 and "replaying Audit with --fresh" in p.stdout + p.stderr, f"{stage.folder}: leanchecker --fresh: {said(p)}")

    nanoda, tools = None, [shutil.which(t, path=path) for t in ("leanexport", "nanoda_bin")]
    if all(tools):
        olean = pkg / ".lake/build/lib/lean"
        p = run("export", [tools[0], "Audit", "--", *names], LEAN_PATH=str(olean))
        need(p.returncode == 0 and p.stdout, f"{stage.folder}: leanexport: {p.stderr[-400:]}")
        (work / f"{stage.folder}.export").write_text(p.stdout, encoding="utf-8")
        (work / f"{stage.folder}.json").write_text(json.dumps({"export_file_path": str(work / f"{stage.folder}.export"), "permitted_axioms": sorted(v.AXIOMS), "unpermitted_axiom_hard_error": True, "num_threads": 1,
                                                               "nat_extension": True, "string_extension": True, "pp_declars": [names[-1]], "pp_to_stdout": True, "print_success_message": True}))
        p = run("nanoda", [tools[1], work / f"{stage.folder}.json"])
        found = re.search(r"Checked (\d+) declarations with no errors", p.stdout + p.stderr)
        used = set(re.findall(r"^axiom (\S+?)(?:\.\{\S*\})? ", p.stdout, re.M))
        need(p.returncode == 0 and found and used <= v.AXIOMS, f"{stage.folder}: nanoda: {said(p)}")
        nanoda = {"program": "nanoda_bin", "declarations_checked": int(found[1]), "axioms": sorted(used)}
    return {"theorems": len(axioms), "false_statements_refused": 1, "true_statements_passed": 1, "nanoda": nanoda, "seconds": seconds}


def proofs(lean, work, jobs):
    receipt = v.recorded_proofs(v.lean_sources())
    init = init_files(lean)
    (work / "lean").mkdir()
    with ThreadPoolExecutor(jobs) as pool: found = list(pool.map(lambda s: package(s, lean, receipt["packages"][v.STAGES.index(s)], work / "lean"), v.STAGES))
    for f in found: f["init_files_sha256"] = init
    return {"toolchain": subprocess.run([lean / "lean", "--version"], capture_output=True, text=True).stdout.strip(), "init_files_sha256": init, "init_as_recorded": init == INIT,
            "packages": {s.folder: f for s, f in zip(v.STAGES, found)}}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--with-lean", action="store_true", help="check the proofs as well")
    ap.add_argument("--toolchain", metavar="DIR", help=f"folder of Lean {v.LEAN}, if it is not the one on PATH")
    ap.add_argument("--jobs", type=int, default=max(2, min(12, v.cores())), metavar="N", help="processes at the same time; the proofs need about 2 GB each (default: cores, at most 12)")
    ap.add_argument("--out", type=Path, metavar="FILE", help="write what was found, with times, as JSON")
    a = ap.parse_args()
    if sys.version_info < (3, 12): ap.exit(2, "ERROR Python 3.12 or later is needed\n")
    if a.toolchain and not a.with_lean: ap.error("--toolchain needs --with-lean")

    def everything(work, report):
        lean = toolchain(a.toolchain) if a.with_lean else None
        report["found"] = v.check(work, max(1, a.jobs), whole_sweep=True)
        said = v.lines(report["found"])
        if lean:
            report["lean"] = found = proofs(lean, work, max(1, min(5, a.jobs)))
            p = found["packages"].values()
            nanoda = [x["nanoda"]["declarations_checked"] for x in p if x["nanoda"]]
            said += [f"Lean: {sum(x['theorems'] for x in p)} theorems in {len(p)} packages without warnings, axioms as in the receipt (at most propext, Classical.choice and Quot.sound)",
                     f"{sum(x['false_statements_refused'] for x in p)} false statements refused, {sum(x['true_statements_passed'] for x in p)} true ones proved from the original theorems",
                     "leanchecker -v --fresh Audit: the kernel checked every declaration of all packages again, Init included",
                     f"nanoda checked {', '.join(f'{n:,}' for n in nanoda)} declarations, no errors" if len(nanoda) == len(p) else "nanoda not found, step left out",
                     f"object files of Init {'as' if found['init_as_recorded'] else 'other than'} in the recorded runs"]
        return said
    return v.run("verify" + " --with-lean" * a.with_lean, everything, a.out)


if __name__ == "__main__":
    sys.exit(main())
