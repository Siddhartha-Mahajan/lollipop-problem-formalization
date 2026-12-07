# The exact lollipop formula: paper and Lean formalization

This repository contains the paper *The Maximum Number of Regions Formed by
n Lollipops* and a Lean 4 formalization of every numbered result in it.

A lollipop is a circle together with the outward radial ray starting at one
point of the circle. For every `n ≥ 0`, the maximum number of regions into
which `n` lollipops divide the plane is

```text
a(n) = 4·C(n,2) + S(n) + n + 1 = ⌊97 n² / 32⌋ − n + 1 − χ(n),
S(n) = ⌊33 n² / 32⌋ − χ(n),
```

where `χ(n) = 1` if `n mod 16 ∈ {1, 2, 8, 14, 15}` and `χ(n) = 0` otherwise
(OEIS A389624).

## Layout

```text
lollipop_formula_final_submission/   paper (LaTeX, PDF) and exact ancillary checks
Lollipop.lean                        root of the formalization
Lollipop/<Result>/Statement.lean     formal statement of each numbered result
Lollipop/<Result>/Proof.lean         its proof
Lollipop/Topology/                   planar topology behind Proposition 2.1
Lollipop/NumberedAxiomAudit.lean     axiom check for all numbered results
JordanCurveTheorem/                  Jordan curve theorem library
archive/                             earlier versions of the paper and the Lean tree
references/                          problem statement and working notes
```

`Lollipop/README.md` lists every numbered result with its Lean statement and
describes the formal model.

## Building

The Lean toolchain is pinned in `lean-toolchain` and Mathlib in
`lake-manifest.json`.

```sh
lake build Lollipop
lake env lean Lollipop/NumberedAxiomAudit.lean
```

The audit prints, for each of the 19 numbered results, the axioms its proof
uses; each list is `[propext, Classical.choice, Quot.sound]`. The library
contains no `sorry`, `admit`, or `axiom` declaration.

The paper is built with

```sh
cd lollipop_formula_final_submission/manuscript
tectonic lollipop_formula.tex
```

and its ancillary exact-arithmetic checks with
`python3 lollipop_formula_final_submission/scripts/run_all_checks.py`.
