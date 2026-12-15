# Conventions for changes to HALean

- Layout: SRC/LEAN is the Lake project with CODE (implementation), SPEC (statements) and PROOF
  (proofs). CODE imports neither SPEC nor PROOF; SPEC imports CODE only.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : HALeanSpec.<name>` in PROOF
  (`SRC/LEAN/PROOF/HALeanProofs/Specs/`). Those theorems are short wrappers around the original
  theorems in `SRC/LEAN/PROOF/HALeanProofs/<Service>/*Spec*.lean`, `*Proofs.lean` and
  `EngineBound.lean`; the statement of the spec must stay definitionally the statement of the
  theorem it wraps.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs too):
  SRC/LEAN/SPEC/HALeanSpec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean.
  SECONDARY = used by another spec's proof: SRC/LEAN/SPEC/HALeanSpec/SECONDARY_SPECS/<Group>.lean.
  Regenerate the graph (SRC/TOOLS/SpecGraph.lean) after changing proofs, and reclassify.
- Each category folder has a README saying what is proved and what is not (open obligations).
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Security, Privacy, Stability, Correctness. The docstrings and
  specs.csv say the same thing. Regenerate it whenever specs change
  (`python3 SRC/TOOLS/gen_specs_csv.py`).
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.
