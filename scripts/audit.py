#!/usr/bin/env python3
"""Build the project modules, check their public contracts, and report every declaration."""
import argparse
import hashlib
import json
import re
import subprocess
import os
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REV = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
VERSION = "v4.37.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WORDS = ("sor" + "ry", "ad" + "mit", "native_" + "decide",
         "un" + "safe", "ax" + "iom", "implemented_" + "by")
BAD = re.compile(r"\b(?:" + "|".join(map(re.escape, WORDS)) + r")\b")
DECL = re.compile(r"^(?:@\[[^\]]+\]\s+)*(?:public\s+)?"
                  r"(theorem|lemma|def|abbrev|structure)\s+([^\s(:{\[]+)")
PRINT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]"
                   r"|does not depend on any axioms)")
WAVE1 = {
    "Problem": "faa6b46fd5ca17ebc853c4c3c685a5a213bc807b68f5f760e205057703034165",
    "MatrixCalculus": "4e70a4981dab9b739345bbf7e862784001c956ca7b1a92c7b25eef6c9f512e41",
}
DAG = {
    "Problem": [], "MatrixCalculus": [], "DiskPicard": ["MatrixCalculus"],
    "RationalData": ["Problem"], "LogFactor": ["MatrixCalculus"],
    "Growth": ["MatrixCalculus"], "LeadingBasis": ["MatrixCalculus"],
    "HalfPlane": ["DiskPicard"], "ColumnOrders": ["Growth"],
    "MinorRatio": ["MatrixCalculus", "RationalData"],
    "Transport": ["Problem", "HalfPlane"], "LocalGauge": ["RationalData", "LogFactor"],
    "ThreeCharts": ["Transport", "LocalGauge", "MinorRatio"],
    "Obstruction": ["ThreeCharts", "LeadingBasis", "ColumnOrders"],
}
MINIMUM = {"bolibrukh_noRealization", "strongRiemannHilbert_false",
           "diskPicard", "basisB", "logFactor_deriv", "regularize", "leadingBasis",
           "halfPlaneFrame", "columnOrders", "ratio_factor", "normalizedFrames",
           "localGauge", "threeCharts", "trace_obstruction",
           "matABC_data", "matCAB", "matABC", "T_matC_fourth",
           "SegmentTransport.join", "SegmentTransport.reverse",
           "LoopRealization.compatible", "NoRealization", "dual_solution_isUnit",
           "hasDerivAt_mat_inv", "hasDerivWithinAt_mat_inv", "coefficient_bound",
           "mat_norm_gauge_le", "hasDerivAt_mat_det_ode", "hasDerivAt_mat_col_iff"}


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL  " + message)


def run(*args, source=None):
    p = subprocess.run(args, cwd=ROOT, input=source, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout.strip()


def sources():
    files = []
    for folder, dirs, leaves in os.walk(ROOT):
        dirs[:] = sorted(set(dirs) - {".git", ".lake", "__pycache__"})
        for name in dirs + leaves:
            item = Path(folder) / name
            require(not item.is_symlink(), str(item.relative_to(ROOT)))
        files.extend((Path(folder) / name).relative_to(ROOT) for name in leaves)
    return sorted(files)


def scan(files):
    hits = []
    for f in files:
        for no, line in enumerate((ROOT / f).read_text(encoding="utf-8").splitlines(), 1):
            if f == Path("Challenge.lean") and line == "  " + WORDS[0]:
                continue
            if BAD.search(line):
                hits.append(f"{f}:{no}")
    require(not hits, "forbidden token at " + ", ".join(hits))
    print(f"Token scan: {len(files)} files, {len(WORDS)} forbidden words, 0 matches outside the Challenge holes")
    for f in files:
        print("  scanned", f)


def declarations(f):
    """Parse the one-command-per-line headers used by the project modules."""
    stack, names = [], {}
    src = (ROOT / f).read_text(encoding="utf-8")
    require(src.startswith("module\n"), str(f))
    require(not re.search(r"\b(?:Tr" + r"ue|opaque)\b", src), "placeholder in " + str(f))
    for no, line in enumerate(src.splitlines(), 1):
        token = line.split()
        if not token:
            continue
        if token[0] in {"namespace", "section"}:
            stack.append((token[0], token[1]))
        elif token[0] == "end":
            require(stack and stack[-1][1] == token[1], f"{f}:{no}")
            stack.pop()
        elif m := DECL.match(line):
            full = ".".join([n for k, n in stack if k == "namespace"] + [m[2]])
            require(full not in names, full)
            names[full] = m[1]
        elif re.match(r"^\s*(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                      r"(?:theorem|lemma|def|abbrev|structure)\s+", line):
            raise SystemExit(f"unrecognized declaration at {f}:{no}")
    require(not stack, f"unclosed block in {f}")
    print(f"{f}: {len(src.splitlines())} lines, {len(names)} declarations",
          dict(Counter(names.values())))
    print("  sha256", hashlib.sha256(src.encode()).hexdigest())
    return names


# Elaborate in a fresh importing client. No local notation of the files is available here.
CLIENT = """import Hilbert21
open Hilbert21 Set
open scoped Matrix.Norms.Operator
set_option autoImplicit false
open Lean in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `Hilbert21 || mod == `Solution then
      for decl in data.constNames do
        for dep in (← Lean.collectAxioms decl) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
            throwError "Unexpected dependency {dep} in {decl}"
      IO.println s!"MODULE-CHECK {mod} {data.constNames.size}"
example : NoRealization := bolibrukh_noRealization
example : ∀ P Q X : Mat, ¬ LoopRealization P Q X matB matA matC := bolibrukh_noRealization
example : ¬ (∀ (A B C : Mat), CompatibleMonodromy A B C →
    ∃ P Q X, LoopRealization P Q X B A C) := strongRiemannHilbert_false
example : NoRealization ↔ ∀ P Q X : Mat, ¬ LoopRealization P Q X matB matA matC := Iff.rfl
example : matA = !![1,1,0,0;0,1,1,0;0,0,1,1;0,0,0,1] := rfl
example : matB = !![3,1,1,-1;-4,-1,1,2;0,0,3,1;0,0,-4,-1] := rfl
example : matC = !![-1,0,2,-1;4,-1,0,1;0,0,-1,0;0,0,4,-1] := rfl
example : (u,d,l,m,r) = (Complex.I,-Complex.I,(-1:ℂ),(1/2:ℂ),(2:ℂ)) := rfl
example : fuchs = coefficient := rfl
example : firstMinor = minor2 := rfl
example : topDet = leadingMinor := rfl
example (P Q X : Mat) (h : LoopRealization P Q X matB matA matC) :
    IsUnit X ∧ PolygonalTransport P Q u [l,d,m] u X (X * matB) ∧
    PolygonalTransport P Q u [m,d,r] u X (X * matA) ∧
    PolygonalTransport P Q u [r,d,l] u X (X * matC) :=
  ⟨h.initial, h.aroundZero, h.aroundOne, h.aroundInfinity⟩
example (P Q X Z : Mat) (a b : ℂ) (h : SegmentTransport P Q a b X Z) :
    ∃ Y : ℝ → Mat, ContinuousOn Y (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Y
        (((b - a) • coefficient P Q (a + t • (b - a))) * Y t) t) ∧ Y 0 = X ∧ Y 1 = Z := by
  obtain ⟨Y, hY, h0, h1⟩ := h
  exact ⟨Y, hY.continuous, hY.ode, h0, h1⟩
example (P Q : Mat) (s : Set ℂ) (hc : IsClosed s) (hb : Bornology.IsBounded s)
    (ho : ∀ z ∈ s, Ordinary z) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ‖fuchs P Q z‖ ≤ K := coefficient_bound P Q hc hb ho
example (Y : ℝ → Mat) (x : ℝ) (D : Mat) (h : HasDerivAt Y D x) (hi : IsUnit (Y x)) :
    HasDerivAt (fun t => (Y t)⁻¹) (-((Y x)⁻¹ * D * (Y x)⁻¹)) x := hasDerivAt_mat_inv h hi
example (Y : ℂ → Mat) (s : Set ℂ) (x : ℂ) (D : Mat) (h : HasDerivWithinAt Y D s x)
    (hi : IsUnit (Y x)) :
    HasDerivWithinAt (fun t => (Y t)⁻¹) (-((Y x)⁻¹ * D * (Y x)⁻¹)) s x :=
  hasDerivWithinAt_mat_inv h hi
"""


def audit(build=True):
    files = sources()
    scan(files)
    version = (ROOT / "lean-toolchain").read_text().strip()
    require(version == "leanprover/lean4:" + VERSION, "toolchain")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = lock["packages"]
    lib = next(p for p in packages if p["name"] == "mathlib")
    require(lib["rev"] == REV and lib["inputRev"] == VERSION, "Mathlib revision")
    require(all(p["type"] == "git" and len(p["rev"]) == 40 for p in packages), "lock")
    print("Mathlib lock:", VERSION, REV)
    print(run("lake", "--version"))
    version_run = run("lake", "env", "lean", "--version")
    require("version " + VERSION[1:] + "," in version_run, "Lean version")
    print(version_run)
    paths = sorted(p for p in files if p.suffix == ".lean")
    require({p.stem for p in paths} == set(DAG) | {"Hilbert21", "Challenge", "Solution"}, "module inventory")
    checked = set()
    for name, parents in DAG.items():
        data = (ROOT / "Hilbert21" / (name + ".lean")).read_bytes()
        imports = re.findall(r"^(?:public )?import Hilbert21[.](\w+)", data.decode(), re.M)
        require(sorted(imports) == sorted(parents) and set(imports) <= checked, "DAG " + name)
        if name in WAVE1:
            require(hashlib.sha256(data).hexdigest() == WAVE1[name], "Wave 1 identity")
        checked.add(name)
    print("Wave 1 hashes and 14-module dependency graph: PASS")
    decls = {}
    for f in paths:
        if f == Path("Challenge.lean"):
            continue
        names = declarations(f)
        require(not (decls.keys() & names.keys()), "duplicate names")
        decls.update(names)
    require({"Hilbert21." + x for x in MINIMUM} <= decls.keys(), "missing declarations")
    print("Total declarations:", len(decls), dict(Counter(decls.values())))
    if build:
        start = time.monotonic()
        built = run("lake", "--wfail", "build")
        print(built)
        require("warning:" not in built and "error:" not in built, "build diagnostics")
        print(f"lake build wall time: {time.monotonic()-start:.2f} s")
        run("lake", "build", "Challenge")
    start = time.monotonic()
    program = "import Solution\n" + CLIENT + "".join(f"#print axioms {name}\n" for name in decls)
    result = run("lake", "env", "lean", "--stdin", source=program)
    extras = re.compile(r"^MODULE-CHECK ([.\w]+) (\d+)$", re.M)
    totals = {k: int(v) for k, v in extras.findall(result)}
    if set(totals) != {"Hilbert21", "Solution"} | {"Hilbert21." + n for n in DAG}:
        print(result)
        raise SystemExit("unexpected module inventory")
    require(sum(totals.values()) >= len(decls), "too few kernel declarations")
    for k, v in totals.items():
        print(f"  {k}: {v} kernel constants")
    print("Lean.collectAxioms including generated constants:", sum(totals.values()), "PASS")
    result = extras.sub("", result).strip()
    pairs = PRINT.findall(result)
    if PRINT.sub("", result).strip():
        print(result)
        raise SystemExit("unexpected compiler output")
    require(Counter(name for name, _ in pairs) == Counter(decls.keys()), "coverage")
    print("Client examples checked:", CLIENT.count("example "))
    used = set()
    for name, values in pairs:
        deps = {v.strip() for v in values.split(",") if v.strip()}
        require(deps <= ALLOWED, name + " " + str(deps - ALLOWED))
        used.update(deps)
    print(result)
    print(f"Client and #print axioms wall time: {time.monotonic()-start:.2f} s")
    print(f"Coverage: {len(pairs)}/{len(decls)} declarations")
    print("Observed union:", ", ".join(sorted(used)))
    print("PASS")


def replay():
    # Replay each target in its own process to keep peak memory low.
    modules = [".".join(p.with_suffix("").parts) for p in sources() if p.suffix == ".lean"]
    for module in modules:
        start = time.monotonic()
        output = run("lake", "env", "leanchecker", "--verbose", module)
        require("replaying " + module in output, "no replay for " + module)
        print(output)
        print(f"  leanchecker exit 0, elapsed {time.monotonic()-start:.2f} s")
    print(f"PASS  leanchecker replayed {len(modules)} modules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=["all", "declarations", "replay"], default="all",
                        help="Run everything, or check a previously built project")
    phase = parser.parse_args().phase
    if phase != "replay":
        audit(build=phase == "all")
    if phase != "declarations":
        replay()
