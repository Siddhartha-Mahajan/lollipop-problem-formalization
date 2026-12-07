# Revision summary

## December 2026, second revision

### Credit and references

- The introduction now attributes the ingredients accurately: the counting
  formula, the seven-point bound, the close-pair lemma (Lemma 3.1 is the
  contrapositive of Lemma 3 of Cutler–Karlsson–Sloane), the forced close pair,
  `a(4) = 45`, and the cluster construction behind the lower bound are due to
  Cutler, Karlsson, and Sloane; intriguing pairs, the five-circle lemma, and
  the values `n <= 7`, `n = 10` to Paulsen; the values through 17 and 19 to
  Mahajan and Chopra.  The optimal cluster sizes were found independently by
  T. Gochman and by Mahajan and Chopra and announced without proof in
  Cutler–Karlsson–Sloane, eq. (34).
- Cutler–Karlsson–Sloane is cited in its published form (J. Integer
  Sequences 29 (2026), Article 26.4.5), with that version's numbering.
  Added Coxeter (inversive coordinates); Alexander duality is cited as
  Hatcher, Corollary 3.45.  Every reference was checked against its source
  (publisher records, the OEIS entries, Paulsen's web page, arXiv).

### Authorship and disclosure

- Authors: Siddhartha Mahajan and Paras Chopra.  Matthias Paulsen is
  thanked in the acknowledgments.
- New section "Use of AI tools" naming the models used for the Lean
  formalization: GPT-5.6 Sol, GPT-6 Astra, and Claude Sonnet 5.5.

### Mathematical and expository revisions

- After a second referee report: the lower-bound arrangement is shown to be
  rational (rational parameters in Lemma 8.4); Lemmas 7.2 and 7.3 are stated
  for `3 x 4` matrices, as in the formalization; small precision fixes in
  Proposition 2.1 (`n >= 1`, the complement identity), Proposition 3.3
  (overlapping stems), Lemma 5.1 (which cliques copying preserves), and the
  appendix column header.

- Three TikZ figures: a lollipop and a seven-point pair; the intriguing
  condition; the base configuration and a pair from the local family.
- Section 3: intuition for each obstruction, the role of the external-tangency
  convention, and the interior statement used in Lemma 3.2(ii) stated
  explicitly.
- Section 8: the sign conditions deciding the four partial intersections are
  defined once; Lemma 8.2 is stated for these strict sign conditions on the
  parameter space `R^2 x (R^2 \ {0})`, as in the formalization.
- Lemma 5.1 is stated for unit weights and proved with vertex weights;
  Lemmas 6.1 and 6.2 are self-contained, and the proof of Lemma 6.1 says why
  copying preserves `K_{r+1}`-freeness.
- Notation: clusters are indexed `0..3` throughout; matrix row and column
  sums are `h_i`, `v_j`; the stem parameter of Lemma 8.3 is `xi`; "partial
  intersection" replaces the second meaning of "component".
- Shorter abstract and outline; Table 2 for the first values; new Section 11
  with concluding remarks and open problems.
- New title, "The Maximum Number of Regions Formed by n Lollipops".
- Figure 3 has a magnified panel of the three stem crossings near the anchor
  of `Q_1`.
- Further renames to avoid clashes: `N_0`, `N_1` for vertex and edge counts in
  Proposition 2.1; `nu_i` and `lambda_i`, `mu_j` in Lemma 3.5; `P, P'` in
  Lemma 7.2; `omega`, `f, g`, `beta, gamma` in Lemma 8.3; `t_0` in Lemma 8.4;
  `o_m` for parity in Proposition 9.1.  Equations that are never referenced
  are unnumbered.

## December 2026, first revision

### Mathematical revisions

- Proposition 2.1: the equality case now assumes only that the lollipops meet
  pairwise in finitely many points and that no point lies on three of them;
  the vertex and edge count covers tangencies and contacts at anchors.
- Lemma 3.5: removed the uniform radius enlargement.  Gram entries in
  `[-1, 0)` already give the contradiction.
- Lemma 5.1: replaced the square-sum tie-breaker by the classical Zykov
  argument (color `0` is transitive in a maximum-weight coloring, then each
  class is replaced by copies of one vertex).  The proof is written with
  vertex weights and reused verbatim for the weighted Turán theorem.
- Lemma 7.2: the compression moves are stated locally (cycles, paths with
  four edges, paths with three edges ending at leaves); the diameter argument
  is no longer needed.
- Lemma 7.3: new proof.  Moving an entry of a column with two entries into an
  empty column in the same row lowers `F` by `2u(c - u)` and preserves the
  star-forest shape; the two terminal shapes are bounded directly.  The proof
  no longer uses the `Γ`/`η` estimate, the exceptional degree list, or the
  closed form for `M(n)`.
- Lower bound: the genericization lemma is removed.  The cluster parameters
  are chosen one at a time, avoiding the finitely many values for which a
  member of the polynomial family passes through an earlier intersection
  point (a quartic and a cubic equation in the parameter).  The blow-up is
  now Lemma 8.4.
- `S(n)` is defined as a maximum over all quadruples, so that
  `S(n) = (3/2)n^2 - M(n)` holds by definition.
- The closed form for `M(n)` and `S(n)` moved to a final section
  (Proposition 9.1), together with the proof of Theorem 1.1 and the table of
  values.
- Theorem 4.1 states the bound and its sharpness only; the closed form is
  quoted from Proposition 9.1.

### Editorial revisions

- Added Section 10 on the Lean formalization, which checks every numbered
  result.
- Renamed the matrix functional `Φ`, the quotient square sum `‖x‖²`, and the
  double-star sums `s, s'` to remove clashes with region counts, colors, and
  class names.
- Cited Turán and Zykov where their arguments are used, and the Lean and
  Mathlib references.

## July 2026

This version substantially revises the supplied manuscript into a
self-contained submission bundle.

## Mathematical revisions

- Replaced the optimization-only statement of the answer by the exact closed
  forms
  
  `S(n) = floor(33 n^2 / 32) - 1_{n mod 16 in {1,2,8,14,15}}`
  
  and
  
  `a_L(n) = floor(97 n^2 / 32) - n + 1 - 1_{n mod 16 in {1,2,8,14,15}}`.
- Reduced the four-variable minimization defining `M(n)` to a one-variable
  parity-sensitive quadratic, evaluated it residue by residue modulo 16, and
  recorded a periodic optimal quadruple for every residue.
- Strengthened Theorem 4.1 to an explicit sharp `n`-only colored Turán bound.
- Added the elementary four-part graph construction proving sharpness of the
  colored extremal theorem independently of the geometry.
- Clarified the universal-coefficient step in the topological argument.
- Made the zero-twin and weighted-twin tie-breaker arguments explicit by
  noting that no other twin class splits under cloning.
- Added an explicit termination argument for support compression.
- Streamlined the small-`n` part of the star-forest estimate using the exact
  formula for `M(n)`.
- Clarified the non-coincidence argument in the local four-crossing family.

## Certificate and reproducibility revisions

- Moved the complete exact rational certificate into an appendix of the paper.
  The appendix contains all 66 decisive signs and reduced fractions.
- Added an exact appendix-to-CSV comparison to the one-command verification
  runner.
- Added an independent integer-only checker for the period-16 formula and
  optimizer pattern.
- Retained the exact rational base verifier and symbolic local-family checker,
  with clearly named outputs.
- Added a README, dependency file, manifest, and SHA-256 checksums.

## Editorial revisions

- Reorganized the opening section around the exact theorem and a four-layer
  proof outline.
- Improved theorem names, cross-references, notation, and transitions.
- Removed development-history language and externalized proof obligations.
- Updated and normalized the bibliography metadata.
- Reworked the appendix table for legible exact fractions.
- Excluded all Lean, audit, and intermediate build files from the final bundle.
