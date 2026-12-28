"""Validate the tracked files before building this submission (Python 3.11+)."""
import json
import re
import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UNWANTED = re.compile(
    r"(^|/)(\.lake|\.cache|__pycache__|\.venv|\.DS_Store|\.env(?:\..*)?|\.ssh|"
    r"\.git-credentials|\.netrc|\.npmrc|id_(?:rsa|ed25519)|credentials(?:\..*)?|"
    r"secrets?(?:\..*)?|tmp|temp)(/|$)|(~|\.(?:bak|tmp|swp|swo|pyc|olean|ilean|"
    r"pem|key|p12|pfx|bundle|zip))$", re.I)
SECRET = re.compile(
    rb"-----BEGIN [A-Z ]*PRIVATE KEY-----|gh[pousr]_[\w]{30,}|github_pat_[\w]{30,}|"
    rb"(?:AKIA|ASIA)[A-Z0-9]{16}|sk-(?:proj-)?[\w-]{24,}|xox[baprs]-[\w-]{20,}|"
    rb"https?://[^/\s:@]+:[^/\s@]+@|"
    rb"(?i:\b(?:password|api[_-]?key|access[_-]?token|client[_-]?secret)\s*[:=]\s*"
    rb"['\"]?[\w+/=-]{12,})")


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL  " + message)


def main():
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    files = set(tracked.decode().split("\0")[:-1])
    required = {"README.md", "LICENSE", "formalization.yaml", "lakefile.toml",
                "comparator.json", "Challenge.lean", "Solution.lean", "SHA256SUMS"}
    require(required <= files, "missing required files")
    lean = []
    for name in sorted(files):
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), f"non-regular file {name}")
        require(not UNWANTED.search(name), f"temporary or credential file {name}")
        data = path.read_bytes()
        require(not SECRET.search(data), f"possible secret in {name}")
        if name in required:
            require(data.strip(), f"empty file {name}")
        if path.suffix != ".lean":
            continue
        lean.append(name)
        lines = data.decode().splitlines()
        require(lines and lines[0] == "module", f"missing module header in {name}")
        require(len(lines) <= 10_000, f"oversized file {name}")
        if name == "Challenge.lean":
            require(len(lines) <= 1000 and len(data) <= 100 * 1024, "Challenge size")
            imports = [s for s in lines if re.search(r"\bimport\b", s)]
            require(imports and all(re.fullmatch(r"(?:public )?import Mathlib(?:\.\w+)*", s)
                                    for s in imports), "Challenge must import only Mathlib")
            print(f"{name}: {len(lines)} lines, {len(data)} bytes")
    print(f"PASS  {len(files)} regular files, no temporary files or secret matches")

    entries = (ROOT / "SHA256SUMS").read_text().splitlines()
    require(all(re.fullmatch(r"[0-9a-f]{64}  .+", s) for s in entries), "checksum format")
    require(sorted(s[66:] for s in entries) == sorted(files - {"SHA256SUMS"}),
            "checksum coverage must include each other tracked file exactly once")
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    require(not any(cfg.get("allowNonModules") for cfg in [lake, *lake["lean_lib"]]),
            "Lake module enforcement disabled")
    require("Apache License" in (ROOT / "LICENSE").read_text() and
            "Version 2.0" in (ROOT / "LICENSE").read_text(), "Apache-2.0 license")
    require(json.loads((ROOT / "comparator.json").read_text()) == {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["Hilbert21.Palomar.bolibrukh_noRealization",
                          "Hilbert21.Palomar.strongRiemannHilbert_false"],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, "unexpected Comparator configuration")
    print(f"PASS  {len(entries)} checksum entries, {len(lean)} Lean modules, 2 targets")


if __name__ == "__main__":
    main()
