# Local obstructions in list edge-colouring

**陈冯鹏宇 (Univeroc)** · Research notes dated 30 December 2026 · First posted 31 December 2026

[中文导读](README.zh-CN.md) · [Proof coverage](VERIFICATION.md) · [Lean sources](lean/) · [Build log](verification/build.txt)

The list edge-colouring conjecture asks whether every finite loopless multigraph with an ordinary proper $k$-edge-colouring can be properly edge-coloured from arbitrary fixed lists of at least $k$ colours per edge. Parallel edges retain their identities.

**The general conjecture and its unrestricted cubic case remain open in this work.** This release studies what a counterexample would force at a vertex and across a cut. It includes Chinese manuscripts and ten Lean files with axiom reports for 74 distinct local declarations.

## A result to start with

Take a path of even positive length with fixed edge lists. The left request forbids colour $a$ on the first edge and the right request forbids $b$ on the last edge. Among **ordered pairs with $a$ different from $b$** for which each request can be met separately, at most one pair fails jointly.

For example, take consecutive lists $\{1,2\}$ and $\{2,3\}$. Avoiding 1 on the first edge forces 2, which forces 3 on the last edge. Thus $(1,3)$ fails jointly even though each request can be met separately. The path argument explains why a second distinct failing pair cannot occur for these same lists. In the graph application the colouring outside the path must remain fixed.

[Proof and assumptions](notes/LECC_ROOT_EVEN_PATH.md#path) · [Lean lemmas](lean/LECC_ROOT_EVEN_PATH.lean)

## Contents

| Question | Result | Scope |
| --- | --- | --- |
| What can one deletion per neighbouring list guarantee? | [Two Hall conditions](notes/LECC_STAR_SCREEN.md#general) test local failure records. [Examples](notes/LECC_STAR_SCREEN_LIMIT.md) show the limit of extending an arbitrary exterior solution unchanged. | The matching problem is local. A passing record need not have a global witness. |
| What can two different exterior solutions supply? | [Joint colour choices](notes/LECC_ALL_ROOT_ASSIGNMENTS.md#minimum) constrain minimum disagreement. [Separate witnesses](notes/LECC_ROOT_AGREEMENT.md#family) handle any root degree. | Each request must keep track of its actual witness. |
| How much freedom remains in a tree? | [Two avoidance requests](notes/LECC_ROOT_UNIQUE.md#unique) each have a unique extension if both families are nonempty and every cross-pair differs on every edge. | The tree and cross-pair hypotheses matter. The graph-level reduction is on paper. |
| When can a smaller side replace a cut? | [Boundary records](notes/LECC_BOUNDARY_SIZE.md#swap) retain simultaneous colour use, equality of names and ordinary colour classes. | A bounded record gives a conditional comparison. Its existence is not guaranteed. |
| Can one restore a third ordinary colour class? | [A path and even-cycle construction](notes/LECC_ROW_RESERVE.md#mono) gives sufficient conditions for reattaching a matching. | Hand proof for the stated cases. |

The short-list model at a deficient root and the full-list model have different minimality hypotheses. The [dependency notes](notes/LECC_D4_DEPENDENCIES_2026-12-30.md) and [scope corrections](VERIFICATION.md#scope) explain why the remaining step cannot be filled by combining separately chosen witnesses.

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The package pins Lean and Mathlib to 4.14.0. From the repository root run

```sh
lake update
lake exe cache get
lake build
lake env python scripts/check.py
```

The last command recompiles the local modules into a fresh temporary directory, treats warnings as errors, and checks the printed axioms. It accepts only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. [Verification details](VERIFICATION.md) distinguish the precise formal statements from their intended graph applications.

## Authorship

This repository records original project work led by 陈冯鹏宇 (Univeroc). OpenAI Codex provided substantial assistance with mathematical exploration, drafting, Lean formalization and checks. References to prior results are included in the notes. The work has not undergone independent peer review. No claim of priority over unpublished or unexamined work is made.
