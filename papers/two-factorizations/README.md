# List edge colouring of regular multigraphs with two 1-factorizations

[Paper (PDF, 5 pages)](LECC_TWO_FACTORIZATIONS.pdf) · [LaTeX](LECC_TWO_FACTORIZATIONS.tex) · [Exact arithmetic check](check_two_factorizations_table.py) · [中文导读](../../README.zh-CN.md)

**陈冯鹏宇 (Univeroc) · 1 January 2027 · AI-assisted draft awaiting independent review**

Let $G$ be a nonempty finite loopless $k$-regular multigraph with $k\ge 3$. Suppose its edge set has exactly two partitions into perfect matchings. The paper gives a proof that $G$ has a proper edge colouring from every assignment of fixed lists of at least $k$ colours per edge.

A partition is counted once regardless of the order of its matchings. Parallel edges retain their identities, and partitions related by graph automorphisms are counted separately when they differ as edge partitions. For example, $K_{3,3}$ has six perfect matchings and exactly two such partitions.

## How the argument works

The two signs can cancel in the usual signed sum. Under the assumption that a list assignment has no solution, marking one edge first forces matching colour counts on the factors that change. Swapping weights on two marked edges then cancels the off-diagonal terms. The cubic coefficient of the resulting identity forces a common set of colours on the changing edges. Section 5 completes the colouring even when the two partitions share some matchings.

## Reproduce the table and build the paper

From this directory, run the first command with Python 3.10 or later and assertions enabled. The second command uses Tectonic to compile the manuscript.

~~~sh
python check_two_factorizations_table.py
tectonic LECC_TWO_FACTORIZATIONS.tex
~~~

The script checks Section 4 for $k=3,\ldots,20$ using exact polynomial arithmetic. The graph argument and the proof for arbitrary $k$ are in the manuscript. See the [verification record](../../VERIFICATION.md#two-factorizations).
