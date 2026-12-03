#!/usr/bin/env python3
"""Turn SpecGraph.lean's output into SRC/LEAN/SPEC/DEPENDENCIES.md and list the classification.
    cd SRC/LEAN && lake env lean --run ../TOOLS/SpecGraph.lean > SPEC/dependencies.json
    python3 ../TOOLS/spec_deps.py SPEC/dependencies.json SPEC/DEPENDENCIES.md
PRIMARY = no other spec's proof uses it; SECONDARY = used by another spec's proof. Prints the
SECONDARY specs (one per line), which must be exactly those in SPEC/HALeanSpec/SECONDARY_SPECS/."""
import json, sys

graph = json.load(open(sys.argv[1]))
used_by = {s: sorted(t for t, ds in graph.items() if s in ds) for s in graph}
short = lambda n: n.split('.', 1)[1]
out = ["# Spec dependencies", "",
       "Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (`dependencies.json`) and",
       "`SRC/TOOLS/spec_deps.py`. An edge A → B means the proof of A uses the proof of B. PRIMARY specs",
       "are the ones no other spec's proof uses; SECONDARY specs are used by another spec's proof.", "",
       "| Spec | Kind | Uses | Used by |", "|---|---|---|---|"]
for s in sorted(graph, key=short):
    kind = "SECONDARY" if used_by[s] else "PRIMARY"
    fmt = lambda xs: ", ".join(f"`{short(x)}`" for x in xs) or "-"
    out.append(f"| `{short(s)}` | {kind} | {fmt(sorted(graph[s]))} | {fmt(used_by[s])} |")
open(sys.argv[2], "w").write("\n".join(out) + "\n")
for s in sorted(graph, key=short):
    if used_by[s]:
        print(short(s))
