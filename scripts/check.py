"""Rebuild the ten local modules in a fresh directory. Use Python 3.10+."""
from __future__ import annotations

from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "LECC_STAR_SCREEN": 12,
    "LECC_STAR_SCREEN_LIMIT": 7,
    "LECC_STAR_SCREEN_PANEL": 6,
    "LECC_ALL_ROOT_ASSIGNMENTS": 10,
    "LECC_ROOT_AGREEMENT": 6,
    "LECC_ROOT_TRIANGLE": 3,
    "LECC_ROOT_EVEN_PATH": 5,
    "LECC_ROOT_BRANCHES": 8,
    "LECC_ROOT_UNIQUE": 9,  # imported by LECC_ROOT_CYCLES
    "LECC_ROOT_CYCLES": 8,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update verification/build.txt")
    args = parser.parse_args()
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.14.0," not in lean:
        raise SystemExit("Expected Lean 4.14.0, got " + lean)
    print(lean, flush=True)
    lines = ["Lean 4.14.0 | Mathlib v4.14.0 | -DwarningAsError=true", ""]
    seen = set()
    with TemporaryDirectory() as build:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [build, env.get("LEAN_PATH", "")]))
        for mod, count in MODULES.items():
            name = mod + ".lean"
            data = (ROOT / "lean" / name).read_bytes().replace(b"\r\n", b"\n")
            digest = hashlib.sha256(data).hexdigest()
            requests = re.findall(r"(?m)^#print axioms\s+(\S+)", data.decode("utf-8"))
            if len(requests) != count:
                raise SystemExit(f"{name}: unexpected #print axioms count")
            res = subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(Path(build) / (mod + ".olean")),
                 str(Path("lean") / name), "--root=lean"],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8",
            )
            if res.returncode != 0:
                sys.exit(res.stdout)
            lines.extend([f"{name}   sha256 (LF) {digest}"])
            out = res.stdout.strip()
            reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
            if len(reports) != count:
                raise SystemExit(f"Unexpected axiom report count in {name}:\n{out}")
            for request, (label, deps) in zip(requests, reports):
                if label != request and not label.endswith("." + request):
                    raise SystemExit(f"{request} mismatches {label}")
                if label in seen:
                    raise SystemExit("Duplicate declaration " + label)
                seen.add(label)
                used = {x.strip() for x in deps.split(",") if x.strip()}
                if not used.issubset(ALLOWED):
                    raise SystemExit(f"{label} has additional axioms: {used - ALLOWED}")
            lines.extend([out, ""])
            print(f"{name}: {count} axiom reports OK", flush=True)
    summary = f"PASS: {len(MODULES)} modules, {len(seen)} distinct declarations."
    lines.append(summary)
    print(summary)
    if args.write:
        (ROOT / "verification" / "build.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
