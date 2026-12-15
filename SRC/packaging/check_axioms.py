#!/usr/bin/env python3
"""Fail unless the proof of every spec in specs.csv (column D) exists and uses only the standard axioms.
    python3 SRC/packaging/check_axioms.py specs.csv <ProofNamespace> <Module> [<Module> ...]
e.g. check_axioms.py specs.csv HALeanProofs PROOF.HALeanProofs
Run from the Lake project folder (it uses `lake env lean`). The proof of a spec is the theorem
<ProofNamespace>.<last part of the name>. A name written with a namespace (HALeanSpec.x) is the
statement: the check also requires that the theorem proves exactly that statement
(`example : HALeanSpec.x := HALeanProofs.x`). Printing the axioms of the statement itself would
pass with no proof at all, so that is never done."""
import csv, re, subprocess, sys, tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
ns, modules = sys.argv[2], sys.argv[3:]
rows = list(csv.reader(open(sys.argv[1], encoding='utf-8')))[1:]
names = [r[3].strip() for r in rows if len(r) > 3 and r[3].strip()]
if not names:
    sys.exit('no Lean names in specs.csv')
full = [f"{ns}.{n.rsplit('.', 1)[-1]}" for n in names]
src = (''.join(f'import {m}\n' for m in modules)
       + ''.join(f'example : {n} := {p}\n' for n, p in zip(names, full) if '.' in n)
       + ''.join(f'#print axioms {p}\n' for p in full))
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
    f.write(src)
r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
out = r.stdout + r.stderr
if r.returncode != 0:
    sys.exit('lean failed (a proof is missing, or does not prove its spec):\n' + out)
# Each line reads "'<name>' depends on axioms: [a, b]" or "'<name>' does not depend on any axioms".
found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
if len(found) != len(full):
    sys.exit(f'expected {len(full)} results, got {len(found)}:\n' + out)
bad = []
for name, axioms in found:
    used = {a.strip() for a in axioms.split(',') if a.strip()}
    if used - ALLOWED:
        bad.append(f'{name}: {sorted(used - ALLOWED)}')
if bad:
    sys.exit('non-standard axioms (sorryAx means a sorry):\n' + '\n'.join(bad))
print(f'axioms ok: {len(full)} specs')
