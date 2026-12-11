# lean-sandbox

A sandbox for learning Lean 4, then AI-assisted theorem proving, then multi-agent prover workflows.

## Setup (already done on this machine)

- `elan` installs Lean toolchains (`~/.elan/bin` must be on your `PATH`; open a new shell or `source ~/.zshenv`).
- The project pins Lean `v4.36.0` and Mathlib `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).
- Fetch the prebuilt Mathlib cache after a fresh clone: `lake exe cache get`.
- Check a file: `lake env lean path/to/File.lean`. Editor: VS Code + the `lean4` extension.

## Curriculum

| Phase | Directory | Topic |
|---|---|---|
| 1 | `LeanSandbox/Basics/` | Lean fundamentals: terms, tactics, induction, Mathlib |
| 2 | `ai-provers/` (TBD) | The LLM-proposes-tactic / Lean-checks loop; build a minimal prover |
| 3 | `multi-agent/` (TBD) | Planner/prover/retriever/critic agents; orchestration; benchmarks |

### Phase 1 lessons
- `L01_Terms.lean`: terms, types, Curry-Howard, first tactics, exercises
