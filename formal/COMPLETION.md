# On the Early Introduction of Colors in DSATUR

Guide to the Lean proofs accompanying the [paper](../paper/dsatur-early-colors-en.pdf) by Yaroslav Bondarenko, December 29, 2026.

## Reproducing the checks

Install Lean via elan, Python 3 and Git. Run the following commands in the `formal` directory.

```sh
lake exe cache get
python3 -B check_completion.py --clean --paranoid
```

The first command downloads the Mathlib cache. The files `lean-toolchain` and `lake-manifest.json` pin Lean 4.37.1 and the dependency versions. The initial setup requires network access. Keep the manifest unchanged when comparing the results with the logs.

The second command copies the project sources into a temporary directory and rebuilds all six libraries, reusing only external dependencies. It checks the source inventory, displays the types of the main theorems, queries the axioms of the named proofs and checks that the import tree of `Completion` includes all library modules. Both `leanchecker` and `leanchecker-paranoid` then replay the module and its dependencies with `--fresh`.

Expect five error messages at the end of the [library log](../completion-audit.txt). In the negative control, line 3 should pass and the deliberately false statements on lines 4–8 should fail. The last two controls use a wrong coefficient for a squared term and a wrong step number, respectively. A successful run exits with status zero and ends with a line beginning with `PASS`.

The axiom check allows only `propext`, `Classical.choice` and `Quot.sound`. The script also scans the sources for proof placeholders and unchecked extensions. The count of 1,027 named theorems and lemmas includes auxiliary results in all six libraries.

To display the statements and check the supplementary module, continue with

```sh
lake build Completion
lake env lean CompletionStatements.lean
lake env python3 -B verify_short.py
```

[ShortBounds.lean](ShortBounds.lean) is checked separately after building `Completion`. The [supplementary log](../short-bounds-audit.txt) records the axiom check for 80 named results and the two independent replay commands.

## Reading the formalization

Names below omit the leading `EarlyColors.` namespace. An injective function ρ from the vertices to the natural numbers represents priority. A larger rank wins a tie in saturation and degree. The flag `false` selects original degree and `true` selects residual degree. Colors are elements of `Fin k`. The assertion `Graph.Trace d ρ f S t` means that a run following the coloring f, starting with the colored set S, makes t early introductions.

For the graph with the added edge, the optimal coloring can be chosen separately for each order. The definition `Graph.MaxDrop` makes the quantifier order explicit. It also specifies the missing edge in the original graph, connectivity, the chromatic number and equality of the sets of optimal colorings. The function `Paper.least` returns zero on an empty domain. Existence is proved separately in the stated ranges.

| Paper | Main definitions and results |
| --- | --- |
| § 1. DSATUR and the cost of a run | [`Graph.Win`](Completion/Engine.lean#L19), [`Graph.residual`](Completion/Engine.lean#L15), [`Graph.Trace`](Completion/Engine.lean#L26), [`Paper.feasible`](Completion/Statement.lean#L14), [`Paper.priceMin`](Completion/Statement.lean#L17), [`Paper.extremal_iff`](Completion/Start.lean#L37) |
| 1.1. Order and early introductions | [`Graph.Schedule`](Completion/OrderRule.lean#L13), [`Graph.fixed_prefix`](Completion/OrderRule.lean#L77), [`Graph.AllEarly`](Completion/CountRule.lean#L15), [`Graph.Trace.schedule`](Completion/CountRule.lean#L54), [`Graph.Schedule.balance`](Completion/CountRule.lean#L20), [`Graph.introduction_count`](Completion/CountRule.lean#L62) |
| Theorem A. Bounds on m(k) | [`Compact.refined_lower`](Refined/Estimate.lean#L122), [`Paper.error`](Completion/Bounds.lean#L110), [`Paper.theta`](Completion/Statement.lean#L70), [`Review.bound_A`](ShortBounds.lean#L1194) |
| Theorem B. Adding one edge | [`Graph.MaxDrop`](Completion/March.lean#L99), [`Paper.prices`](Completion/Statement.lean#L20), [`Compact.V.all_pairs`](Completion/AllPairs.lean#L83), [`Review.edge_bound`](ShortBounds.lean#L118) |
| Theorem C. A bound on representatives | [`Graph.Growth.Rigid.near_rainbow`](Refined/Rigidity.lean#L63), [`Paper.rigid_finite`](Completion/Bounds.lean#L72), [`Paper.limit_full`](Completion/Limits.lean#L92) |
| Theorem D. A graph and a pair of graphs | [`Review.upper20`](ShortBounds.lean#L1217), [`Flex.universal`](Completion/FOptimal.lean#L11), [`Flex.barrier`](Completion/FOptimal.lean#L46) |
| 2.1. The nine-vertex example | [`Example.implicit_edge`](Completion/Nine.lean#L53), [`Example.hard`](Completion/Nine.lean#L78), [`Example.easy`](Completion/Nine.lean#L106), [`Example.nine`](Completion/Nine.lean#L123), [`Paper.minimum_three_all`](Completion/Statement.lean#L93) |
| 2.2. The first construction | [`Compact.upper`](EarlyColors/Upper.lean#L95), [`Paper.compact_both`](Completion/Statement.lean#L99) |
| 3.1. Large vertices | [`Graph.Trap.enough`](EarlyColors/Trap.lean#L79), [`Graph.Trap.isolated`](EarlyColors/Thin.lean#L66) |
| 3.2. Neighborhoods of an initial pair | [`Graph.Hard.starts`](EarlyColors/Strong.lean#L31), [`Graph.high_tied`](EarlyColors/High.lean#L226), [`Graph.Hard.large`](EarlyColors/Strong.lean#L23), [`Graph.Growth.prepare`](Growth/Trace.lean#L118) |
| 3.3. A lower bound on the order | [`Compact.strong_lower`](EarlyColors/Strong.lean#L155) |
| 3.4. A witness | [`Graph.Growth.Locked.witness`](Growth/Exchange.lean#L38), [`Graph.Growth.Locked.after`](Growth/Exchange.lean#L75) |
| 3.5. Late introductions | [`Graph.Growth.Book.suffix`](Growth/Suffix.lean#L51) |
| 3.6. Exchanging two pairs | [`Graph.Growth.prior`](Refined/Partner.lean#L135), [`Graph.Growth.partner`](Refined/Partner.lean#L64) |
| 3.7. A set of witnesses | [`Graph.Growth.Book.skip`](Refined/Reduce.lean#L26), [`Graph.Growth.Book.witness_set`](Completion/ExactWitness.lean#L17), [`Graph.Growth.Book.budget`](Refined/Reduce.lean#L73), [`Compact.refined_lower`](Refined/Estimate.lean#L122) |
| 4.1. Representatives outside neighborhoods | [`Graph.Growth.Rigid.Panel.capacities`](Refined/Capacity.lean#L125) |
| 4.2. Pairs of different types | [`Graph.Growth.Rigid.opposite`](Refined/Pairs.lean#L97), [`Graph.Growth.Rigid.rigid_bound`](Refined/Rigidity.lean#L22), [`Paper.full_at`](Completion/Bounds.lean#L43) |
| § 5. A clique and its precoloring | [`Graph.Growth.CoreClique.hard_clique`](CoreClique/Main.lean#L80), [`Paper.with_clique`](Completion/Consequences.lean#L46), [`Paper.prescribe`](Completion/Start.lean#L13), [`Paper.precolour`](Completion/Start.lean#L56) |
| 6.1–6.2. A common palette | [`Flex.universal`](Completion/FOptimal.lean#L11), [`Flex.Shape`](Completion/FBarrier.lean#L12), [`Flex.resources`](Completion/FBarrier.lean#L55), [`Flex.barrier_arith`](Completion/FOptimal.lean#L19), [`Flex.barrier`](Completion/FOptimal.lean#L46), [`Flex.joint`](Completion/FLimits.lean#L12) |
| 6.3. The smaller graph | [`Trim.attained`](ShortBounds.lean#L1168), [`Trim.improve`](ShortBounds.lean#L1180), [`Review.upper20`](ShortBounds.lean#L1217) |
| Remark in § 6. The deficit of representatives | [`SplitBound.obstruction`](SplitBound/Result.lean#L58), [`Paper.deficit`](Completion/Consequences.lean#L18), [`Paper.deficit_limit`](Completion/Consequences.lean#L30) |
| 7.1–7.2. Witnesses and the cost of a pair | [`Graph.Growth.investigate`](Completion/PairStartOrder.lean#L25), [`Book.pairCover`](Completion/PairCover.lean#L17), [`Book.weightedBound`](Completion/PairCost.lean#L148), [`Study.lowpair_finite`](Completion/PairLimit.lean#L21), [`pair_liminf`](Completion/PairLimit.lean#L73) |
| 7.3–7.4. Distribution of the classes | [`Study.concentration`](Completion/Concentration.lean#L33), [`Study.other_side`](Completion/Concentration.lean#L47), [`Study.square`](Completion/Concentration.lean#L67), [`beta_lower`](Completion/SpreadLimit.lean#L86), [`sharp`](Completion/SpreadLimit.lean#L99), [`Study.holes`](Completion/TripleCount.lean#L158), [`Study.extract`](Completion/TripleExtract.lean#L64), [`family_limit`](Completion/TripleLimit.lean#L64) |
| 7.5. Triples and the number of exceptions | [`Family`](Completion/TripleExtract.lean#L52), [`Family.excess`](Completion/TripleSwap.lean#L29), [`Family.links`](Completion/TripleDeficit.lean#L75), [`Family.deficit`](Completion/TripleDeficit.lean#L49), [`Family.total_errors`](Completion/TripleTotal.lean#L35), [`rigid_triples`](Completion/TripleResult.lean#L15) |
| 7.6–7.7. Edge directions and a clique | [`edge_direction`](Completion/TripleDirection.lean#L40), [`redirect`](Completion/TripleDirection.lean#L64), [`ReprFor`](Completion/ClipPaint.lean#L15), [`pair_labels`](Completion/ClipColor.lean#L74), [`Family.free_count`](Completion/ClipPaint.lean#L61), [`Family.forced`](Completion/ClipResult.lean#L34), [`forced_clique`](Completion/ClipLimit.lean#L28) |
| 7.8. A clique in the second neighborhood | [`Opening.twice`](Completion/HighLink.lean#L69), [`Sheet.orient`](Completion/HighSide.lean#L85), [`Sheet.spent`](Completion/HighCount.lean#L60), [`Sheet.high`](Completion/HighClique.lean#L66), [`TopPairs`](Completion/HighClique.lean#L18), [`GoodDegrees`](Completion/HighDegree.lean#L18), [`high_clique`](Completion/HighResult.lean#L14) |
| 7.9. Joining the cliques and the four edges | [`TopPairs.before_bound`](Completion/JoinBudget.lean#L33), [`Family.joined`](Completion/JoinFinite.lean#L60), [`Joined`](Completion/JoinFinite.lean#L29), [`FourEdges`](Completion/JoinPattern.lean#L20), [`Joined.pattern`](Completion/JoinPattern.lean#L74), [`Joined.totals`](Completion/JoinTotal.lean#L26), [`joint_clique`](Completion/JoinResult.lean#L16) |
| After 7.9. A uniform bound on nonneighbors | [`Escape.conflict`](Completion/JoinEscape.lean#L23), [`TopPairs.shift`](Completion/JoinRotate.lean#L74), [`Joined.merge`](Completion/JoinTotal.lean#L68), [`joint_clique`](Completion/JoinResult.lean#L16) |
| 7.10. Size and location of the clique | [`Strong.change`](Completion/CoreSwitch.lean#L24), [`Strong.late`](Completion/CoreLate.lean#L42), [`Strong.Stage.clique`](Completion/CoreReserve.lean#L76), [`Strong.build`](Completion/CoreBuild.lean#L22), [`Strong.sides`](Completion/CoreSides.lean#L24), [`Strong.result`](Completion/CoreLimits.lean#L25), [`strong_core`](Completion/CoreResult.lean#L15) |
| § 8. Minima and limits | [`Paper.minimum_three_all`](Completion/Statement.lean#L93), [`Paper.sandwich`](Completion/Statement.lean#L61), [`Flex.gaps`](Completion/FLimits.lean#L56), [`Flex.gap23`](Completion/FLimits.lean#L42), [`Flex.threeStar`](Completion/FLimits.lean#L97), [`Flex.conditional`](Completion/FLimits.lean#L108), [`Flex.limits_m`](Completion/FLimits.lean#L150), [`Flex.limits_original`](Completion/FLimits.lean#L162), [`Flex.limits_M`](Completion/FLimits.lean#L156), [`Review.chain`](ShortBounds.lean#L13), [`Review.three`](ShortBounds.lean#L66), [`Review.gap26`](ShortBounds.lean#L1230) |

### Cliques in Section 8

The theorem [`Graph.Growth.minimum_cliques`](Completion/MinimumCliques.lean#L41) is stated directly for graphs of order m(k). The definition [`Graph.Growth.Boundary`](Completion/Boundary.lean#L13) specifies all four numerical sequences and the vertex sets. The convergence hypothesis applies to any subsequence. The theorem [`Graph.Growth.clique_boundary`](Completion/MinimumCliques.lean#L26) proves the same conclusion without the minimality assumption when s/√k → 1.

### Correspondence with the notation in the paper

In Lemma 1.1, [`Graph.Schedule`](Completion/OrderRule.lean#L13) records the vertex list and the colored sets at the beginning and end of the segment. A constant rank allows arbitrary tie-breaking. In [`Graph.fixed_prefix`](Completion/OrderRule.lean#L77) the existence of one injective order precedes the quantifier over all extensions. In [`Graph.introduction_count`](Completion/CountRule.lean#L62), having k − 2 early introductions is equivalent to [`Graph.AllEarly`](Completion/CountRule.lean#L15). Both results hold for either degree rule.

In Lemmas 3.5 and 3.7, exactly k − j + 1 colors are unused just before the first vertex of color j is selected. The set in Lemma 3.7 has exactly |Cᵢ| − 2 vertices. The Lean statement of this lemma uses e for the excess s.

For the short names in Section 7, supply the prefix `Graph.Growth.`. The namespace `Strong` contains the lemmas on the second exchange. In `Study G f x y S d a`, the parameter a corresponds to e in the paper and d + a corresponds to s. The set `S i` contains the vertices colored before the first use of color i. The order of the colors is determined by first appearance in the run, independently of their labels in `Fin k`.

In Proposition 7.3 the coefficient of η² after expansion is −2. The inequality [`Study.square`](Completion/Concentration.lean#L67) retains the square needed for the limit argument. In Corollary 7.4 this yields liminf B/s ≥ √(2/c² − 1) for 0 < c < √2. For c = 1 we get B/s → 1 and e/s → 0.

In Proposition 7.5 the triples are indexed by vertices w in T, with J(w) the set of pairs assigned to w. In [`rigid_triples`](Completion/TripleResult.lean#L15) the error count is divided by s². Both orders of two triples and the diagonal are included in the count. The result [`Family.links`](Completion/TripleDeficit.lean#L75) checks that the witnesses are nonadjacent and that the neighbor of the earlier witness has a second edge into the earlier triple. For Corollary 7.7, [`Family.forced`](Completion/ClipResult.lean#L34) bounds the number of discarded triples by 4(⌊√E⌋ + 1), where E is the sum of the two error counts. The finite bound uses [`Rich`](Completion/TripleDeficit.lean#L35) and the hypothesis on [`radius`](Completion/ClipResult.lean#L26). The limit is taken in [`forced_clique`](Completion/ClipLimit.lean#L28).

In Proposition 7.8 the properties of the pairs are collected in [`TopPairs`](Completion/HighClique.lean#L18). The first vertex of each pair lies in X and the second in Y. The second vertices form a clique. In [`high_clique`](Completion/HighResult.lean#L14) the errors in the two degree estimates are bounded uniformly over all selected pairs by a quantity that is o(s).

After Proposition 7.9, each retained representative has at most |H′| − |Z| nonneighbors among the indicated vertices. This follows from [`Joined.merge`](Completion/JoinTotal.lean#L68) and the two size limits. The predicate [`FourEdges`](Completion/JoinPattern.lean#L20) specifies the complete set of edges between two triples. The function [`patternErrors`](Completion/JoinPattern.lean#L25) counts exceptions.

In Corollary 7.10 the quantity δ is [`Strong.shortage`](Completion/CoreLate.lean#L40). Inequality (7) on earlier pairs is proved in [`TopPairs.before_bound`](Completion/JoinBudget.lean#L33), which counts all classes with two neighbors outside the selected triples, including pairs. After the exchange, [`Strong.change`](Completion/CoreSwitch.lean#L24) requires a proper coloring only on the graph with the vertex deleted. In [`Strong.Stage.clique`](Completion/CoreReserve.lean#L76) the auxiliary index is again chosen among later pairs. The theorem [`Strong.build`](Completion/CoreBuild.lean#L22) gives the lower bound k − s − 6 − 2(e + 1 + δ). The limit δ/s → 0 is proved in [`Strong.result`](Completion/CoreLimits.lean#L25).

The minimum [`Paper.m`](Completion/Bounds.lean#L28) uses original degree. The minimum [`Paper.M₀`](Completion/Statement.lean#L47) calls for a pair for original degree, while [`Paper.M`](Completion/Bounds.lean#L29) requires a single pair that works with both rules. For k ≥ 338 the upper bound is 2k + ⌊√(8k/3)⌋ + 20 for m(k) and 2k + ⌊√(8k/3)⌋ + 21 for M₀(k) and M(k). For the unrestricted minima, the lower and upper limits of the normalized excess lie between 1 and √(8/3). For the class in Proposition 6.2, the normalized excesses of [`Flex.ms`](Completion/FMin.lean#L31), [`Flex.ms₀`](Completion/FMin.lean#L32) and [`Flex.ms₂`](Completion/FMin.lean#L33) all converge to √(8/3). The gap bound of 23 applies unconditionally only within this class.

### Scope of the checks

The logs certify the statements encoded in Lean. Use the links above to compare them with the mathematical text. One stronger theorem may imply several statements in the paper, and some arguments combine several lemmas. Neither open question in Section 8 is assumed as an axiom. The existence of the unrestricted limit for m(k) and the eventual equality of m(k) and M₀(k) both remain open.
