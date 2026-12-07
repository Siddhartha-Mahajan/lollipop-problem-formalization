# Theorem 4.1: proof guide

The paper states that if `D` and `E` are graphs on the same `n` vertices,
`D` is `K₄`-free, and `E` is `K₅`-free, then

```text
|D| + |E| + |D ∩ E| ≤ S(n),
```

and that for every `n` there are such graphs with equality.

The Lean statement represents the two graphs by one four-coloring:

| color | membership | weight |
|---|---|---:|
| `zero` | neither graph | 0 |
| `A` | `E \ D` | 1 |
| `B` | `D \ E` | 1 |
| `X` | `D ∩ E` | 3 |

`DGraph` selects colors `B` and `X`; `EGraph` selects colors `A` and `X`.
Thus the color weight of an unordered pair is exactly its contribution to
`|D| + |E| + |D ∩ E|`.  Lean's `orderedColorWeight` counts both orientations,
so the theorem divides it by two.

## Where the names in `Proof.lean` come from

1. `ColoredGraph`, `DGraph`, `EGraph`, `orderedColorWeight`, and the complete
   colored-Zykov cloning proof are in `Lollipop/Lemma_5_1/Proof.lean`.
2. `Lollipop.Manuscript.Lemma_5_1.proof` is the numbered façade for the Zykov
   reduction.  It returns an extremal feasible coloring `Cmax`, proves that the
   original objective is no larger, and proves that `Cmax` is ready for the
   zero-twin quotient.
3. `zeroTwin_colored_turan_bound` is proved earlier in
   `Lollipop/Theorem_4_1/Proof.lean`. It forms the quotient, proves preservation
   of the objective, and passes the concrete quotient data to the lower layers.
4. The weighted Turan theorem that produces the `3`- and `4`-partitions is
   proved in `Lollipop/Lemma_6_1/Proof.lean`.
5. Intersection of those partitions into the `3 × 4` matrix and the blocker
   algebra are proved in `Lollipop/Lemma_6_2/Proof.lean`.
6. Support compression and the star-forest bound are proved in
   `Lollipop/Lemma_7_2/Proof.lean` and `Lollipop/Lemma_7_3/Proof.lean`; the
   matrix theorem is assembled in `Lollipop/Theorem_7_1/Proof.lean`.
7. Sharpness (`colored_turan_sharp`, at the end of `Proof.lean`) takes a
   quadruple attaining `S(n)`, partitions `Fin n` into four classes of those
   sizes (`canonicalQuadCluster`, in `Lollipop/Lemma_7_2/Proof.lean`), and
   colors the pairs `0` inside a class, `A` between the first two classes,
   and `X` otherwise.

## Records in the proof

Some internal identifiers contain the word `Certified`.  These are dependent
Lean records bundling a quotient, weights, partitions, or a matrix with proofs
of their properties.  Theorem 4.1 takes no such record as an assumption; its
proof constructs every one of them from the coloring and the two
clique-freeness proofs.
