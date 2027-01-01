# Multi-Module Lean 4 Proof Packages (`tree-pkg-v1`)

Large Research Tree proofs (such as multi-module formalizations of root conjectures) that exceed the single-issue tactic sandbox limits (`160 KB` / `4,000` lines, tactic-only body) can be verified and archived as standalone Lean 4.36.0 + Mathlib source packages.

## Package Layout

Place each package under `formal/proofs/<slug>/` and list `<slug>` in `tree-packages.json`:

```text
formal/proofs/<slug>/
  manifest.json
  src/
    <EntryModule>.lean
    ...
```

### Rules & Restrictions

1. **Unmodified official statements**: Packages must not modify `formal/BitBudget.lean`, `formal/ResearchTree.lean`, `formal/BitBudgetL4.lean`, or any other root statement file. CI compiles all official modules fresh from `formal/` and rejects any basis hash mismatch or module shadowing.
2. **Pure source only**: Symlinks and compiled artifacts (`.olean`, `.ilean`, `.c`, `.o`, `.trace`) are forbidden inside `src_dir`.
3. **No escapes or axioms**: Comments and strings are stripped during static scanning; declarations may not use `sorry`, `admit`, `axiom`, `unsafe`, `extern`, `implemented_by`, `native_decide`, `initialize`, or `builtin_initialize`. Circular imports and reserved root namespaces (`Mathlib`, `Init`, `Std`, `Lean`, `Lake`, etc.) are forbidden.
4. **Kernel audit**: CI compiles every module in topological order using Lean `4.36.0` + Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), typechecks an audit module tying every claimed term directly to the exact official Research Tree goal, and requires zero warnings, zero `sorryAx`, and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## CLI Workflow

1. Initialize `manifest.json`:

```bash
python -I tree_packages.py init formal/proofs/cd005 \
  --root CD-005 \
  --entry CD005OwnerPatch \
  --owner-id 85719815 \
  --user wjc1207 \
  --target CD-005-S=CD005OwnerPatch.S_closed \
  --target CD-005-X=CD005OwnerPatch.X_closed \
  --target CD-005-JOINT=CD005OwnerPatch.Joint_closed \
  --target CD-005=CD005OwnerPatch.Conjecture_closed
```

2. Validate metadata and source tree hash:

```bash
python -I tree_packages.py validate formal/proofs/cd005
```

3. Compile all modules from scratch and run the kernel audit:

```bash
python -I tree_packages.py check formal/proofs/cd005 --jobs 2 --memory 5120
```

4. Register `"cd005"` in `tree-packages.json` and open a PR; `.github/workflows/tree-packages.yml` verifies the package cleanly on `ubuntu-latest`.
