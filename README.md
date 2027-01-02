# Structural reductions and local obstructions in list edge-colouring

**陈冯鹏宇 (Univeroc)** · Research notes dated December 2026 to 2 January 2027 · First posted 31 December 2026

[中文导读](README.zh-CN.md) · [Research archive](research/README.md) · [Two 1-factorizations](papers/two-factorizations/) · [Cubic special cases](special-cases/README.md#en) · [Four reductions](reductions/README.md) · [Three candidates](candidates/README.md) · [Proof coverage](VERIFICATION.md) · [Lean sources](lean/) · [Build log](verification/build.txt)

The list edge-colouring conjecture asks whether every finite loopless multigraph with an ordinary proper $k$-edge-colouring can be properly edge-coloured from arbitrary fixed lists of at least $k$ colours per edge. Parallel edges retain their identities.

**The general conjecture and its unrestricted cubic case remain open in this work.**

<a id="nested-triangles"></a>
## Iterated triangle expansions

[Manuscript in Chinese](research/audit/LECC_NESTED_TRIANGLES.md) · [Finite checker](research/audit/verify_nested_triangles.py) · [Set-based cross-check](research/audit/check_nested_sets.py) · [Verification limits](VERIFICATION.md#nested-triangles)

**The v0.6.0 manuscript removes the one-round restriction.** Start with a finite loopless bipartite multigraph of maximum degree three. Replace a degree-three vertex by a triangle, attaching the three old edges to distinct vertices. Repeat any finite number of times, including at newly created vertices. The manuscript gives a computer-assisted proof that the resulting graph is edge-colourable from arbitrary fixed lists of at least three colours per edge.

The proof keeps joint choices at the three attachment points until the final bipartite matching step. Both Python checks pass. They share the same templates and verify finite claims used in the induction. The full argument awaits independent review.

### Research archive

The [topic guide](research/README.md), [catalogue](research/INDEX.md), [evidence files](research/evidence/README.md) and [corrections](research/CORRECTIONS.md) collect the project’s manuscripts, examples, Lean sources and computational records. The archive includes provisional claims and limitations. Its historical source files are separate from the versioned Lean projects below.

## Regular multigraphs with exactly two 1-factorizations

[Read the five-page paper](papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) · [LaTeX source](papers/two-factorizations/LECC_TWO_FACTORIZATIONS.tex) · [Check the table](papers/two-factorizations/check_two_factorizations_table.py) · [Verification scope](VERIFICATION.md#two-factorizations)

**Theorem in the v0.5.0 draft.** Let $k\ge 3$. If a nonempty finite loopless $k$-regular multigraph has exactly two partitions of its edges into perfect matchings, it admits a proper edge colouring from any fixed lists of at least $k$ colours per edge. We ignore the order of the matchings and distinguish parallel edges. The two partitions may share matchings.

**Consequence.** Any ordinarily $k$-edge-colourable $k$-regular counterexample must have at least four such partitions. The proof handles cancellation between two factorizations of opposite signs by exchanging the weights on two marked edges.

This AI-assisted manuscript awaits independent review. The Python check covers the arithmetic in Section 4 for $3\le k\le 20$.

## Two earlier cubic cases

* **[Six endpoints per component](special-cases/README.md#six)**. In an ordinarily three-edge-colourable loopless cubic multigraph with three-element lists, suppose the edges omitting one particular colour form a matching. If each component after deleting it contains at most six of its endpoints, the graph has a list edge-colouring. The [Lean theorem](special-cases/lean/LECC_OMIT_SIX.lean) concludes a colouring of all edges.
* **[Independent diamond chains](special-cases/LECC_DIAMOND_TRANSFER.md)**. On three specified cubic graphs of orders 8, 10 and 16, each original edge may independently be replaced by a chain of any nonnegative length. All resulting graphs are three-edge-choosable for arbitrary static lists. This is a computer-assisted proof with [reproducible finite checks](special-cases/README.md#run) and a [local Lean proof of the coefficient transfer](special-cases/LECC_DIAMOND_LOCAL.md).

<a id="reductions"></a>
## Four structural reductions

The project assigns these results its internal grade **A / V2** for removing intermediate requirements at arbitrary size, with the proofs and hypotheses checked step by step within the project. [Verification details](VERIFICATION.md#reductions) separate the hand proofs from the Lean results.

1. **[Removing nontrivial odd cuts of size k](reductions/README.md#odd-cuts)**. For every $k\ge3$, it suffices to handle connected $k$-regular graphs admitting ordinary $k$-edge-colourings in which all nontrivial odd cuts have size greater than $k$. The construction preserves the palette and transfers solutions in both directions.
2. **[Large girth and cyclic edge-connectivity five](reductions/README.md#cubic)**. A failure for three lists would yield a sequence of simple cubic examples with widely separated list changes. Every choice of a colour and a maximal matching in its support would leave linearly many vertex-disjoint obstructions, measured against the number of vertices with incident lists that differ.
3. **[Filling a connected bipartite part at optimum cost](reductions/README.md#body)**. On a specified family, a transformation preserves the minimum number of uncoloured edges. From any complete colouring of the new bipartite part, each attainable missing-colour vector can be reached in steps using at most three colours and changing at most six endpoint entries.
4. **[Prescribed distant positions and expansion of every colour support](reductions/README.md#supports)**. After deletion of any subset of a designated matching, the graph and each colour support retain a uniform positive expansion bound. The reduction transfers exact sets of uncoloured edges in each copy of the input.

The hypotheses differ across the four results. In particular, the graph used for the last recolouring statement need not have the bipartite structure required in the third result.

<a id="candidates"></a>
## Three candidate reductions

The [candidate directory](candidates/README.md) lists three results awaiting a project contribution grade. The four reductions above retain their existing grade.

1. **[Local palettes](candidates/LECC_LOCAL_STAR.md#theorem)**. For $k\ge3$, bounding the union of incident lists by $\lfloor k^2/2\rfloor$ at each vertex suffices.
2. **[Splitting the palette](candidates/LECC_PALETTE_BLOCKS.md#remaining)**. Under the local bound it suffices to consider instances in which no colour set meets every list in a fixed number $a$ of entries with $0<a<k$.
3. **[Moving across a list change](candidates/LECC_CROSSING_TRANSFER.md)**. If a counterexample exists, one can select a graph and starting edge so that every colouring after its deletion admits a sequence of at most $8(4k+1)$ moves to an edge with a different list. One edge remains uncoloured.

The first two equivalences share a [Lean 4.35.0 proof chain](candidates/lean/) with [12 axiom reports](candidates/verification/build.txt). The third is a hand proof with [finite checks](candidates/scripts/check_transfer.py). The local results below use Lean 4.14.0 and have [74 separate reports](verification/build.txt).

## A local result with Lean lemmas

Take a path of even positive length with fixed edge lists. The left request forbids colour $a$ on the first edge and the right request forbids $b$ on the last edge. Among **ordered pairs with $a$ different from $b$** for which each request can be met separately, at most one pair fails jointly.

For example, take consecutive lists $\{1,2\}$ and $\{2,3\}$. Avoiding 1 on the first edge forces 2, which forces 3 on the last edge. Thus $(1,3)$ fails jointly even though each request can be met separately. The path argument explains why a second distinct failing pair cannot occur for these same lists. In the graph application the colouring outside the path must remain fixed.

[Proof and assumptions](notes/LECC_ROOT_EVEN_PATH.md#path) · [Lean lemmas](lean/LECC_ROOT_EVEN_PATH.lean)

## Local results and proof strategy

| Question | Result | Scope |
| --- | --- | --- |
| What can one deletion per neighbouring list guarantee? | [Two Hall conditions](notes/LECC_STAR_SCREEN.md#general) test local failure records. [Examples](notes/LECC_STAR_SCREEN_LIMIT.md) show the limit of extending an arbitrary exterior solution unchanged. | The matching problem is local. A passing record need not have a global witness. |
| What can two different exterior solutions supply? | [Joint colour choices](notes/LECC_ALL_ROOT_ASSIGNMENTS.md#minimum) constrain minimum disagreement. [Separate witnesses](notes/LECC_ROOT_AGREEMENT.md#family) handle any root degree. | Each request must keep track of its actual witness. |
| How much freedom remains in a tree? | [Two avoidance requests](notes/LECC_ROOT_UNIQUE.md#unique) each have a unique extension if both families are nonempty and every cross-pair differs on every edge. | The tree and cross-pair hypotheses matter. The graph-level reduction is on paper. |
| When can a smaller side replace a cut? | [Boundary records](notes/LECC_BOUNDARY_SIZE.md#swap) retain simultaneous colour use, equality of names and ordinary colour classes. | A bounded record gives a conditional comparison. Its existence is not guaranteed. |
| Can one restore a third ordinary colour class? | [A path and even-cycle construction](notes/LECC_ROW_RESERVE.md#mono) gives sufficient conditions for reattaching a matching. | Hand proof for the stated cases. |

The short-list model at a deficient root and the full-list model have different minimality hypotheses. The [dependency notes](notes/LECC_D4_DEPENDENCIES_2026-12-30.md) and [scope corrections](VERIFICATION.md#scope) explain why the remaining step cannot be filled by combining separately chosen witnesses.

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The root package pins Lean and Mathlib to 4.14.0. The [candidate proofs](candidates/README.md) and [special cases](special-cases/README.md#run) have separate Lean 4.35.0 build directories. From the repository root run

```sh
lake update
lake exe cache get
lake build
lake env python scripts/check.py
```

The last command recompiles the local modules into a fresh temporary directory, treats warnings as errors, and checks the printed axioms. It accepts only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. [Verification details](VERIFICATION.md) distinguish the precise formal statements from their intended graph applications.

## Authorship

This repository records original project work led by 陈冯鹏宇 (Univeroc). OpenAI Codex provided substantial assistance with mathematical exploration, drafting, Lean formalization and checks. References to prior results are included in the notes. The work has not undergone independent peer review.
