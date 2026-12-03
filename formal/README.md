# Layout rules for this repository (VeriApps store layout)

All Lean files are under `SRC/LEAN`, in one of three folders, each its own Lake
library (`lakefile.toml`, `srcDir`):

| Folder | Library | Holds | May import |
|---|---|---|---|
| `SRC/LEAN/CODE` | `HALean` (+ the `Exe/*` executable roots) | the translated engine, core and template code, and the JSON-lines drivers | Lean core and std only |
| `SRC/LEAN/SPEC` | `Spec` | statements: `SPECS_FOR_HUMANS/<Security\|Privacy\|Stability\|Correctness>/<Topic>.lean` (primary), `SECONDARY_SPECS/` (needed only to prove a primary one) | `CODE`, other `SPEC` modules |
| `SRC/LEAN/PROOF` | `HALeanProofs` | every theorem, lemma and proof-only definition | everything |

A spec is `def <name>_spec : Prop := ...` with a doc comment; a primary one starts it
with `PRIMARY SPEC`. Its theorem is `theorem <name> : <name>_spec` in `PROOF`.
`specs.csv` is written from the `PRIMARY SPEC` comments by `check-specs.sh --write`
(skill `veriapps-specs`); do not edit it by hand.

Module roots: `CODE` modules keep their names (`HALean.Core.Types`); proof modules
are `HALeanProofs.*`, because one module root cannot belong to two Lake libraries.
Theorem names and namespaces are unchanged.

## Deviations
- Only the Lean files are under `SRC`. `bridge/`, `protocol/`, `tools/`, `tests/`, `demo/`
  and `upstream/` stay where they are: the build recipe (`veriapps-build.toml`), the CI
  workflows and the differential tests refer to those paths.
- Most theorems stay plain lemmas in `PROOF` (about 1,700, in `HALeanProofs.*`). Only
  headline guarantees a user of the engine would care about are specs; see `specs.csv`.
- `HALeanProofs/Automation/EngineBound.lean` is not imported by `HALeanProofs.lean` (it was
  not imported by `HALean.lean` before the move either).
