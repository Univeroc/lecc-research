"""Rebuild the six-terminal theorem and its dependencies in a fresh directory. Use Python 3.10+."""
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
    "GeneralListEdgeColoringSpec": 1,
    "LocalStar": 2,
    "PaletteBlocks": 9,
    "LECC_OMIT_PART": 3,
    "LECC_OMIT_ORDER": 3,
    "LECC_OMIT_RUN": 1,
    "LECC_OMIT_TASKS": 3,
    "LECC_OMIT_STAGE": 1,
    "LECC_OMIT_PAINT": 2,
    "LECC_OMIT_GATE": 3,
    "LECC_OMIT_SEPARATE": 2,
    "LECC_OMIT_RESTORE": 3,
    "LECC_OMIT_SWITCH": 2,
    "LECC_OMIT_SAME": 3,
    "LECC_OMIT_PIN": 2,
    "LECC_OMIT_SEGMENT": 3,
    "LECC_OMIT_SPREAD": 3,
    "LECC_MATCHING_OMISSIONS": 4,
    "LECC_OMIT_TAKE": 2,
    "LECC_OMIT_AREA": 2,
    "LECC_OMIT_FOOT": 2,
    "LECC_OMIT_TWO": 2,
    "LECC_OMIT_MARKED": 2,
    "LECC_OMIT_ARRANGE": 1,
    "LECC_OMIT_STRIP": 1,
    "LECC_OMIT_TAG": 2,
    "LECC_OMIT_ROOM": 5,
    "LECC_OMIT_PACK": 2,
    "LECC_OMIT_BOARD": 2,
    "LECC_OMIT_DUO": 3,
    "LECC_OMIT_CROSS": 3,
    "LECC_OMIT_FLEX": 2,
    "LECC_OMIT_CLASH": 2,
    "LECC_OMIT_HALVES": 2,
    "LECC_OMIT_FLEX_FOUR": 2,
    "LECC_OMIT_REPLIES": 1,
    "LECC_OMIT_WEAVE": 3,
    "LECC_OMIT_SIX": 4,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update verification/build.txt")
    args = parser.parse_args()
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.35.0," not in lean:
        raise SystemExit("Expected Lean 4.35.0, got " + lean)
    print(lean, flush=True)
    lines = ["Lean 4.35.0 | Mathlib v4.35.0 | -DwarningAsError=true", ""]
    seen = set()
    with TemporaryDirectory() as build:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [build, env.get("LEAN_PATH", "")]))
        for mod, count in MODULES.items():
            name = mod + ".lean"
            data = (ROOT / "lean" / name).read_bytes().replace(b"\r\n", b"\n")
            forbidden = re.search(rb"\b(?:sorry|unsafe|admit|axiom|native_decide|implemented_by)\b", data)
            if forbidden:
                raise SystemExit(f"Unexpected token in {name}: {forbidden[0]}")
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
