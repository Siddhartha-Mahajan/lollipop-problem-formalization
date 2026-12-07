# Formalization of the numbered results

Each numbered result of the paper
(`lollipop_formula_final_submission/manuscript/lollipop_formula.tex`) has a
directory `Lollipop/<Result>/` with two files:

- `Proof.lean` — the development needed for the result, ending with
  `theorem proof : CoreStatement` in the namespace
  `Lollipop.Manuscript.<Result>`;
- `Statement.lean` — the statement `Statement` as it should be read against
  the paper, and `theorem holds : Statement := proof`, so that the kernel
  checks the displayed statement itself.

`Lollipop/NumberedAxiomAudit.lean` prints the axioms of all nineteen `holds`
theorems; each depends only on `propext`, `Classical.choice`, and
`Quot.sound`.

## The formal model

| Paper | Lean |
|---|---|
| lollipop `L(c, r, u)` | `Concrete.Lollipop` (center `c`, nonzero radial vector `v`, radius `‖v‖`) |
| circle, stem, anchor | `circle = {x : ‖x - c‖ = ‖v‖}`, `stem = {c + t•v : t ≥ 1}`, `anchor = c + v` |
| arrangement of `n` lollipops | `Arrangement n = Fin n → Lollipop` |
| number of regions `F` | `regionCount A = Nat.card (ConnectedComponents (FreeSpace A))` |
| `q(L, M)` | `pairExcess L M` (components of the compactified intersection, minus one) |
| `#(L ∩ M)` | `pairCrossingCount L M = (L.carrier ∩ M.carrier).ncard` |
| hypothesis of the equality case of Prop. 2.1 | `IsGeneric A`: finite pairwise intersections, no point on three carriers |
| `S(n)`, `M(n)` | `TheoremOneManuscript.manuscriptS n`, `concreteM n` (finite extrema over quadruples) |
| `χ(n)`, `δ_r` | `residueIndicator n`, `residueCorrection r` |
| graphs `D, E` and `σ(D, E)` | `ColoredGraph V` with `DGraph` (colors `B, X`), `EGraph` (colors `A, X`); `orderedColorWeight = 2σ` |
| `3 × 4` matrix, `Φ(U)` | `NatMatrix`, `matrixFNat U` |
| star forest | `IsSupportStarForest`: the support has no path with three edges |

`regionCount` is a `Nat.card`, which is `0` for an infinite type; Theorem 1.1
therefore also states that every arrangement has finitely many regions.

## Results

| Result | Directory | Statement |
|---|---|---|
| Theorem 1.1 | `Theorem_1_1` | finiteness of regions; `S(n) = ⌊33n²/32⌋ − χ(n)`; the largest region count is `4C(n,2) + S(n) + n + 1 = ⌊97n²/32⌋ − n + 1 − χ(n)` |
| Proposition 2.1 | `Proposition_2_1` | `F − n − 1 ≤ Σ q(L_i, L_j)`; equality with `Σ #(L_i ∩ L_j)` under `IsGeneric` |
| Lemma 3.1 | `Lemma_3_1` | a close pair has at most two mixed points |
| Lemma 3.2 | `Lemma_3_2` | intriguing pairs: at most one outside mixed point per side, and two force disjoint stems |
| Proposition 3.3 | `Proposition_3_3` | `q ≤ 7`, `≤ 5` if close or intriguing, `≤ 4` if both |
| Lemma 3.4 | `Lemma_3_4` | every four lollipops contain a close pair |
| Lemma 3.5 | `Lemma_3_5` | every five lollipops contain an intriguing pair |
| Theorem 4.1 | `Theorem_4_1` | `σ(D, E) ≤ S(n)` for `K₄`-free `D` and `K₅`-free `E`, with equality attained for every `n` |
| Lemma 5.1 | `Lemma_5_1` | a maximum-weight feasible coloring that is a blow-up of a complete nonzero-colored quotient |
| Lemma 6.1 | `Lemma_6_1` | weighted Turán inequality (ordered-pair form) |
| Lemma 6.2 | `Lemma_6_2` | weighted blocker inequality `(3/2)‖x‖² + 2w(A) + 2w(B) ≥ M(n)` |
| Theorem 7.1 | `Theorem_7_1` | `Φ(U) ≥ M(n)` for every `3 × 4` natural matrix |
| Lemma 7.2 | `Lemma_7_2` | support compression to a star forest |
| Lemma 7.3 | `Lemma_7_3` | `Φ(U) ≥ M(n)` for star-forest matrices |
| Proposition 8.1 | `Proposition_8_1` | the rational base table and its forty crossings |
| Lemma 8.2 | `Lemma_8_2` | pairwise chamber stability |
| Lemma 8.3 | `Lemma_8_3` | the polynomial family: two distinct members meet in four transverse points, none an anchor |
| Lemma 8.4 | `Lemma_8_4` | the four-cluster blow-up with the Karlsson crossing count, finite intersections and no triple point |
| Proposition 9.1 | `Proposition_9_1` | `32M(n) = 15n² + δ_r`, `32S(n) = 33n² − δ_r`, and the floor form |

## Organization

The `Proof.lean` files import one another along the chain Lemma 7.2 → 6.1 →
6.2 → 5.1 → Theorem 4.1 → Proposition 2.1, after which two branches,
Lemma 3.1 → 3.4 and Lemma 8.2 → Proposition 8.1 → Lemma 8.3, meet in
Lemma 8.4.  Lemma 7.3, Theorem 7.1, and Proposition 9.1 branch off near the
start.  Shared definitions sit in the earliest file that needs them, so a file
may contain material used by later results.
`Lollipop/Topology/` proves the planar topology behind Proposition 2.1 and
assembles Theorem 1.1 (`Topology/ConcreteMaximum.lean`); it uses the Jordan
curve theorem from `JordanCurveTheorem/`.

The formal proof of Proposition 2.1 does not use homology. It inserts the
lollipops one at a time and cuts each new lollipop, at its intersections with
the earlier ones, into arcs whose interiors avoid them
(`Topology/Carrier/`). Each such arc divides exactly one existing region into
two (by collars and the Jordan curve theorem), so the number of regions grows
by the number of arcs minus one; this gives the inequality, and under
`IsGeneric` the count is exact.
