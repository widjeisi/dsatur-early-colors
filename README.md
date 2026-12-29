# On the Early Introduction of Colors in DSATUR

Yaroslav Bondarenko · December 29, 2026

[По-русски](README.ru.md) · [Русская версия (PDF)](paper/dsatur-early-colors-ru.pdf)

[English paper (PDF)](paper/dsatur-early-colors-en.pdf) · [LaTeX source](paper/dsatur-early-colors-en.tex) · [Guide to the Lean proofs](formal/COMPLETION.md)

Suppose DSATUR selects the vertices, but at each step we may assign any available color. How small can a graph be if every optimal coloring must introduce all colors after the second while a previously used color is still available, no matter how ties are broken?

For chromatic number k, the minimum order is 2k + Θ(√k). Adding a single edge can eliminate the need for early introductions while preserving all optimal colorings.

For k ≥ 338, the paper gives two constructions.

| Construction | Upper bound on the order | Paper |
| --- | --- | --- |
| One extremal graph | 2k + ⌊√(8k/3)⌋ + 20 | Proposition 6.3 |
| A pair differing by one edge, valid for both degree rules | 2k + ⌊√(8k/3)⌋ + 21 | Proposition 6.1 |

Section 3 proves the general lower bound. Proposition 6.2 establishes the optimal coefficient √(8/3) for a restricted class. Section 8 explains what remains open for general graphs.

## Building the paper

The LaTeX source includes the figure. Compile with Tectonic or run XeLaTeX twice with the AMS article class, Computer Modern Unicode fonts and TikZ installed.

```sh
tectonic paper/dsatur-early-colors-en.tex
```

## Checking the proofs

The [proof guide](formal/COMPLETION.md) links the paper's numbered statements to their Lean declarations. Both editions share the same proof sources and verification logs. Some source comments are in Russian. The libraries also contain auxiliary results from earlier drafts.

Install Lean through elan, Git and Python 3. From the root of the extracted archive run

```sh
cd formal
lake exe cache get
python3 -B check_completion.py --clean --paranoid
lake build Completion
lake env python3 -B verify_short.py
```

The [library log](completion-audit.txt) covers 1,027 named theorems and lemmas across six libraries. Five deliberately false statements at the end are negative controls and must fail. The [supplementary log](short-bounds-audit.txt) covers 80 named theorems and lemmas in [ShortBounds.lean](formal/ShortBounds.lean), including the improved bounds in Sections 6 and 8.

## Checking the examples

The [example script](checks/two_cliques.py) constructs the two graphs in Proposition 6.1 and the smaller graph in Proposition 6.3 for 25 values of k. It tests both degree rules. For the smaller graph, the tie-breaking order deliberately selects a different first vertex of S. Compare your results with the [recorded output](checks/two_cliques.txt).

Run the following commands from the archive root. The example script requires NumPy. The second command checks the SHA-256 sums. Run it before rebuilding either PDF, since a new build can change PDF metadata.

```sh
python3 checks/two_cliques.py
shasum -a 256 -c SHA256SUMS.txt
```

## Licenses

Both editions of the paper, including the figures and LaTeX sources, are licensed under [CC BY 4.0](paper/RIGHTS.md). The software and its documentation are licensed under [MIT](LICENSE).
