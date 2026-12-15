#!/usr/bin/env python3
"""Write specs.csv from the PRIMARY spec docstrings.

    python3 SRC/TOOLS/gen_specs_csv.py [repository root]

Every `/--PRIMARY SPEC ... -/ def <name> : Prop` in
SRC/LEAN/SPEC/HALeanSpec/SPECS_FOR_HUMANS/<Folder>/<Group>.lean becomes one row, in file
order, under its folder (Security, Privacy, Stability, Correctness) and topic (the group's
file name, in words). The description is the docstring on one line, so specs.csv and the
docstrings cannot say different things."""
import csv, re, sys
from pathlib import Path

root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[2])
specs = root / "SRC" / "LEAN" / "SPEC" / "HALeanSpec" / "SPECS_FOR_HUMANS"
SPEC = re.compile(r"/--PRIMARY SPEC\n(.*?)-/\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?def\s+(\S+)", re.S)

rows = [["Folder", "Topic", "Description", "Lean name"]]
for folder in ("Security", "Privacy", "Stability", "Correctness"):
    files = sorted((specs / folder).glob("*.lean")) if (specs / folder).is_dir() else []
    found = [(f, SPEC.findall(f.read_text())) for f in files]
    if not any(specs_ for _, specs_ in found):
        continue
    rows.append([folder, "", "", ""])
    for f, specs_ in found:
        if not specs_:
            continue
        topic = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", f.stem)
        rows.append(["", topic[0] + topic[1:].lower(), "", ""])
        for doc, name in specs_:
            name = name.removeprefix("_root_.")
            if not name.startswith("HALeanSpec."):
                name = "HALeanSpec." + name
            rows.append(["", "", " ".join(doc.split()), name])

with open(root / "specs.csv", "w", newline="") as out:
    csv.writer(out, quoting=csv.QUOTE_ALL, lineterminator="\n").writerows(rows)
print(f"{sum(1 for r in rows if r[3] and r[3] != 'Lean name')} specs")
