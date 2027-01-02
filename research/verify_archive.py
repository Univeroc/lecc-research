"""Verify the archived file list. Python 3.10+, standard library only."""
from pathlib import Path, PurePosixPath
import csv
import hashlib

def main():
    root = Path(__file__).resolve().parent
    seen = set()
    total = 0
    with (root / "MANIFEST.tsv").open(encoding="utf-8", newline="") as inp:
        for row in csv.DictReader(inp, delimiter="\t"):
            rel = PurePosixPath(row["path"])
            path = (root / rel).resolve()
            if rel in seen or not path.is_relative_to(root) or not path.is_file():
                raise SystemExit(f"Invalid or missing file: {rel}")
            data = path.read_bytes()
            if len(data) != int(row["bytes"]) or hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise SystemExit(f"Content mismatch: {rel}")
            total += len(data)
            seen.add(rel)
    if not seen:
        raise SystemExit("The manifest is empty.")
    print(f"Verified {len(seen)} files ({total} bytes).")

if __name__ == "__main__":
    main()
