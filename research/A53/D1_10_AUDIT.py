"""Audit the 126 saved n=10 D1 task results without rerunning SAT."""
import collections
import json
from pathlib import Path

from batch_d1 import tasks

root = Path(__file__).resolve().parent
folder = root / "d1_runs" / "10"
expected = list(tasks(10))
assert len(expected) == 126
files = sorted(folder.glob("task_*.result"))
assert len(files) == 126
counts = collections.Counter()
for i, (task, path) in enumerate(zip(expected, files)):
    assert path.name == f"task_{i:04}.result"
    saved = json.loads(path.read_text(encoding="utf-8"))
    normalized_task = json.loads(json.dumps(task))
    assert saved["input"] == normalized_task
    assert saved["result"]["status"] == "UNSAT"
    assert saved["result"]["case"] == task["case"]
    counts[task["case"]] += 1
assert counts == {"L": 63, "X": 63}
print(f"PASS: {len(expected)} exact task inputs, L={counts['L']}, X={counts['X']}, all UNSAT")
