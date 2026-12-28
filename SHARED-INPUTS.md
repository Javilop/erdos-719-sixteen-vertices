# Which checks suffice for orders 14, 15 and 16?

The [Lean proof](formal/SharedInputs.lean) removes a redundant graph hypothesis and connects the remaining triple hypothesis to the four ranges of the [nine-row proof](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/short/SHORT.md). This is a joint check of the implications for [f2baa5](https://erdosproblemaday.com/submission/f2baa5), [xmmwsu](https://erdosproblemaday.com/submission/xmmwsu) and [g5y72m](https://erdosproblemaday.com/submission/g5y72m).

## One graph hypothesis follows from another

The old [Inputs](formal/Twenty.lean#L13-L18) has four fields. In Lean, `inputs_iff_three` proves the exact equivalence

```lean
Inputs ↔ NineCheck ∧ CutGraphCheck ∧ DeletionCheck
```

Here is the reverse direction, the one needed for use. The only omitted field is [LinkGraphCheck](formal/FiniteGraph.lean#L14-L20). For a nonempty irreducible link on $q\le 11$ active points with $g$ edges, apply [DeletionCheck](formal/DeletionTable.lean#L13-L32) at $p=15$. The stability condition is then vacuous. We get $q\ge5$, $g\ge q+3$ and, for $q\ge6$, $g\ge q+5$. At $q=5$ this gives $3g\ge24$. At $6\le q\le11$ we have $3(q+5)\ge4(q+1)$. These settle the unconditional lines.

If the graph is [Rich](formal/Grow.lean#L13-L15), take the matching extension guaranteed there. Its residual graph forbids reductions for every nonempty matching. In particular it forbids them with the size restriction of [StableAt](formal/Stable.lean#L37-L39) for $p=10$. Thus the first conditional row of the very same deletion table gives $2q\le g$, also when $q=11$. This finishes the omitted field. It needs no separate graph search.

## Audit the three remaining conditions once

* **NineCheck**. [ShortChain.lean](formal/ShortChain.lean) is byte-identical to [the file for xhqdnr](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/short/ShortChain.lean), rebuilt here with this project's imports. Its theorem `Short.ordinary` proves NineCheck under precisely the following exclusions of minimal counterexamples with spanning maximum packing.

| Argument | Packing size | Support | Computation |
|---|---|---|---|
| BaseCases | 3–7, or 8 | at most $2p+1$ for size $p$ through 7, or at most 10 for 8 | 2,157 classes |
| RemainingEight | 8 | 11–17 | 14,458 classes |
| LowNine | 9 | at most 12 | 27,579 classes |
| HighNine | 9 | 13–19 | 160,428 classes |

Packing sizes at most two are settled in Lean. In the LowNine row, supports of size at most eight cannot carry nine triples without a repeated pair. On eight points each vertex occurs at most three times, giving at most eight triples. See the [replay instructions](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/NINE-REPLAY.md) for the two nine-row lists.

* **CutGraphCheck** and **DeletionCheck**. The [fourteen-point checks](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/2fff8438b3bfd6431264da0b197e666a1d107c2d/REVIEW-f2baa5.md) give the mapping to the graph computations. The statement files [FiniteGraph](formal/FiniteGraph.lean), [DeletionTable](formal/DeletionTable.lean) and [Nine](formal/Nine.lean) are unchanged from the fourteen-point and fifteen-point versions.

## What follows

`inputs_from_ranges` constructs the original four-field object from the four triple exclusions and the two graph checks. With that object:

* `through_sixteen_from_ranges` proves the rank-three decomposition for **every** $n\le16$ and every family on $n$ points. This includes the [14](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/2fff8438b3bfd6431264da0b197e666a1d107c2d) and [15](https://github.com/Javilop/erdos-719-fifteen-vertices/tree/c881605d0ed602c560a96a8bd771bbf9a7b09359) cases.
* `twenty_from_ranges` gives the same conclusion for all ranks at least three with simplex packing number at most twenty.

Both statements keep all six obligations visible. The current Lean run proves the implications. It does not certify the external enumerations. In particular the low nine-row calculation has to be checked once for this route. The separate unconditional dense statements are unchanged.

The [negative tests](ci/negative-lean.py) remove individual arguments or omit support 12 or 13 at the split, then change the two conclusion bounds. The original copies must elaborate and each changed copy must fail in its proof. [Audit.lean](formal/Audit.lean) includes the new chain in the standard-axiom audit and fresh kernel replay.

Written by Javi Lopez with OpenAI Codex.
