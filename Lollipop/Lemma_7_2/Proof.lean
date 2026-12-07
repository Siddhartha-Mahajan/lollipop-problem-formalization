import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
Algebraic identities used in the lollipop formula paper.

This file records the exact quadratic quantities appearing in the blocker
and matrix steps.
-/

namespace Lollipop

open BigOperators

/-- The four-cluster quadratic cost `M`: this is the term subtracted from
`(3/2)n^2` in the colored Turan bound. -/
def quadCost (a b c d : ℚ) : ℚ :=
  (3 / 2 : ℚ) * (a^2 + b^2 + c^2 + d^2) + 2 * a * b

/-- The four-cluster excess contribution `S` for labeled clusters, with the
penalized pair labeled `(a,b)`. -/
def clusterExcess (a b c d : ℚ) : ℚ :=
  3 * (a*b + a*c + a*d + b*c + b*d + c*d) - 2 * a*b

/-- The elementary identity connecting the two forms of the four-cluster
functional. -/
theorem clusterExcess_eq (a b c d : ℚ) :
    clusterExcess a b c d =
      (3 / 2 : ℚ) * (a + b + c + d)^2 - quadCost a b c d := by
  unfold clusterExcess quadCost
  ring

/-- Finite max/min duality used to pass from the four-cluster maximum `S` to
the quadratic minimum `M`. -/
theorem sup_const_sub_eq_const_sub_inf
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (C : ℚ) (g : ι → ℚ) :
    s.sup' hs (fun x => C - g x) = C - s.inf' hs g := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    have hmin : s.inf' hs g ≤ g x := Finset.inf'_le (f := g) hx
    linarith
  · rw [Finset.le_sup'_iff]
    rcases Finset.exists_mem_eq_inf' hs g with ⟨x, hx, hxinf⟩
    refine ⟨x, hx, ?_⟩
    rw [hxinf]

/-- One algebraic step in the blocker argument: a lower bound for the blocker
cost gives an upper bound for the colored objective. -/
theorem sigma_le_from_blocker
    {n Q a b M S sigma : ℚ}
    (hsigma : sigma = (3 / 2 : ℚ) * n^2 - ((3 / 2 : ℚ) * Q + 2*a + 2*b))
    (hblock : (3 / 2 : ℚ) * Q + 2*a + 2*b ≥ M)
    (hS : S = (3 / 2 : ℚ) * n^2 - M) :
    sigma ≤ S := by
  rw [hsigma, hS]
  linarith

/-- Row sums of a `3 x 4` rational matrix. -/
def rowSum (U : Fin 3 → Fin 4 → ℚ) (i : Fin 3) : ℚ :=
  ∑ j : Fin 4, U i j

/-- Column sums of a `3 x 4` rational matrix. -/
def colSum (U : Fin 3 → Fin 4 → ℚ) (j : Fin 4) : ℚ :=
  ∑ i : Fin 3, U i j

/-- The matrix quadratic form from the paper. -/
def matrixF (U : Fin 3 → Fin 4 → ℚ) : ℚ :=
  (∑ i : Fin 3, (rowSum U i)^2) +
  (∑ j : Fin 4, (colSum U j)^2) -
  (1 / 2 : ℚ) * (∑ i : Fin 3, ∑ j : Fin 4, (U i j)^2)

end Lollipop

/-!
Concrete finite definitions of the manuscript's four-cluster extrema.

The original skeleton treated `M` and `S` as abstract functions.  This module
defines them as finite extrema over bounded integer quadruples summing to `n`
and proves the exact duality

`S(n) = (3/2)n^2 - M(n)`.
-/

namespace Lollipop

open BigOperators

/-- Bounded quadruples used to enumerate all nonnegative integer quadruples
with total `n`. -/
abbrev QuadVec (n : ℕ) := Fin 4 → Fin (n + 1)

/-- Sum of the four entries of a bounded quadruple. -/
def quadVecSum {n : ℕ} (q : QuadVec n) : ℕ :=
  ∑ i : Fin 4, (q i : ℕ)

/-- All bounded quadruples whose entries sum to `n`. -/
def quadVecs (n : ℕ) : Finset (QuadVec n) :=
  Finset.univ.filter (fun q => quadVecSum q = n)

/-- The quadruple `(0,0,0,n)`, used to witness nonemptiness. -/
def endpointQuad (n : ℕ) : QuadVec n :=
  fun i =>
    if i = (3 : Fin 4) then
      ⟨n, Nat.lt_succ_self n⟩
    else
      ⟨0, Nat.succ_pos n⟩

/-- The finite search space is nonempty for every `n`. -/
theorem quadVecs_nonempty (n : ℕ) : (quadVecs n).Nonempty := by
  refine ⟨endpointQuad n, ?_⟩
  simp [quadVecs, quadVecSum, endpointQuad, Fin.sum_univ_four]

/-- Rational coercion of one component of a bounded quadruple. -/
def quadEntry {n : ℕ} (q : QuadVec n) (i : Fin 4) : ℚ :=
  ((q i : ℕ) : ℚ)

/-- Four-cluster quadratic cost on a bounded quadruple. -/
def quadVecCost {n : ℕ} (q : QuadVec n) : ℚ :=
  quadCost (quadEntry q 0) (quadEntry q 1) (quadEntry q 2) (quadEntry q 3)

/-- Four-cluster excess on a bounded quadruple. -/
def quadVecExcess {n : ℕ} (q : QuadVec n) : ℚ :=
  clusterExcess (quadEntry q 0) (quadEntry q 1) (quadEntry q 2) (quadEntry q 3)

/-- The manuscript's `M(n)`, concretely as a finite minimum. -/
def concreteM (n : ℕ) : ℚ :=
  (quadVecs n).inf' (quadVecs_nonempty n) quadVecCost

/-- The manuscript's `S(n)`, concretely as a finite maximum. -/
def concreteS (n : ℕ) : ℚ :=
  (quadVecs n).sup' (quadVecs_nonempty n) quadVecExcess

/-- Membership in `quadVecs n` says that the rational sum of the entries is
`n`. -/
theorem quadEntry_sum_eq_of_mem {n : ℕ} {q : QuadVec n}
    (hq : q ∈ quadVecs n) :
    quadEntry q 0 + quadEntry q 1 + quadEntry q 2 + quadEntry q 3 = (n : ℚ) := by
  rw [quadVecs, Finset.mem_filter] at hq
  have hsum : quadVecSum q = n := hq.2
  unfold quadVecSum at hsum
  simp [Fin.sum_univ_four] at hsum
  unfold quadEntry
  exact_mod_cast hsum

/-- On every quadruple summing to `n`, the excess is `(3/2)n^2` minus the
quadratic cost. -/
theorem quadVecExcess_eq_const_sub_cost {n : ℕ} {q : QuadVec n}
    (hq : q ∈ quadVecs n) :
    quadVecExcess q =
      (3 / 2 : ℚ) * (n : ℚ)^2 - quadVecCost q := by
  unfold quadVecExcess quadVecCost
  rw [clusterExcess_eq]
  rw [quadEntry_sum_eq_of_mem hq]

/-- Concrete finite-extremum form of `S(n) = (3/2)n^2 - M(n)`. -/
theorem concreteS_eq_concreteM (n : ℕ) :
    concreteS n = (3 / 2 : ℚ) * (n : ℚ)^2 - concreteM n := by
  unfold concreteS concreteM
  have hcongr :
      (quadVecs n).sup' (quadVecs_nonempty n) quadVecExcess =
        (quadVecs n).sup' (quadVecs_nonempty n)
          (fun q => (3 / 2 : ℚ) * (n : ℚ)^2 - quadVecCost q) := by
    exact Finset.sup'_congr
      (s := quadVecs n) (t := quadVecs n)
      (H := quadVecs_nonempty n)
      (f := quadVecExcess)
      (g := fun q => (3 / 2 : ℚ) * (n : ℚ)^2 - quadVecCost q)
      rfl
      (fun q hq => quadVecExcess_eq_const_sub_cost hq)
  rw [hcongr]
  exact sup_const_sub_eq_const_sub_inf (quadVecs n) (quadVecs_nonempty n)
    ((3 / 2 : ℚ) * (n : ℚ)^2) quadVecCost

/-- The finite minimum is bounded above by every admissible quadruple. -/
theorem concreteM_le_quadVecCost {n : ℕ} {q : QuadVec n}
    (hq : q ∈ quadVecs n) :
    concreteM n ≤ quadVecCost q := by
  unfold concreteM
  exact Finset.inf'_le (f := quadVecCost) hq

/-- A convenient version of `concreteM_le_quadVecCost` for ordinary natural
quadruples. -/
theorem concreteM_le_quadCost_of_sum
    {a b c d n : ℕ} (hsum : a + b + c + d = n) :
    concreteM n ≤
      quadCost (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) := by
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  have hc : c ≤ n := by omega
  have hd : d ≤ n := by omega
  let q : QuadVec n := fun i =>
    if i = (0 : Fin 4) then
      ⟨a, Nat.lt_succ_of_le ha⟩
    else if i = (1 : Fin 4) then
      ⟨b, Nat.lt_succ_of_le hb⟩
    else if i = (2 : Fin 4) then
      ⟨c, Nat.lt_succ_of_le hc⟩
    else
      ⟨d, Nat.lt_succ_of_le hd⟩
  have hq : q ∈ quadVecs n := by
    simp [quadVecs, quadVecSum, q, Fin.sum_univ_four, hsum]
  have hmin := concreteM_le_quadVecCost hq
  simpa [quadVecCost, quadEntry, q] using hmin

end Lollipop

/-!
Basic natural-matrix form of the `3 x 4` matrix theorem.

The manuscript's matrix theorem is about nonnegative integer matrices.  This
module fixes that exact type and proves the unconditional small-total and
exceptional-star branches used in Section 7.
-/

namespace Lollipop

open BigOperators

/-- A `3 x 4` matrix with nonnegative integer entries. -/
abbrev NatMatrix := Fin 3 → Fin 4 → ℕ

/-- Coerce a natural matrix to the rational matrix used by `matrixF`. -/
def matrixOfNat (U : NatMatrix) : Fin 3 → Fin 4 → ℚ :=
  fun i j => (U i j : ℚ)

/-- Rational value of the matrix quadratic form on a natural matrix. -/
def matrixFNat (U : NatMatrix) : ℚ :=
  matrixF (matrixOfNat U)

/-- Sum of squares of all entries of a natural matrix, as a rational. -/
def entrySqNat (U : NatMatrix) : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 4, (U i j : ℚ)^2

/-- Total mass of a natural matrix. -/
def matrixTotalNat (U : NatMatrix) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 4, U i j

/-- The matrix theorem (Theorem 7.1), stated for the exact integer matrix type. -/
def MatrixTheoremStatement : Prop :=
  ∀ U : NatMatrix, matrixFNat U ≥ concreteM (matrixTotalNat U)

end Lollipop

/-!
Intersection matrices for the blocker step.

The weighted blocker lemma intersects a three-partition and a four-partition
of the quotient vertices.  This file proves the bookkeeping that the
manuscript states as "squaring after grouping can only increase the sum of
squares": the intersection matrix has the expected row and column sums, and
its entry-square sum dominates the original square-sum of the vertex weights.
-/

namespace Lollipop

open BigOperators

variable {ι : Type*} [Fintype ι]

private theorem sum_partition_indicator_eq
    (f : ι → Rat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) :
    (∑ i : Fin 3, ∑ j : Fin 4, ∑ v : ι,
        if p3 v = i ∧ p4 v = j then f v else 0) =
      ∑ v : ι, f v := by
  classical
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    intro j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  let i3 := p3 v
  let j4 := p4 v
  have hi3 : p3 v = i3 := rfl
  have hj4 : p4 v = j4 := rfl
  rw [hi3, hj4]
  rcases i3 with ⟨i3, hi3lt⟩
  rcases j4 with ⟨j4, hj4lt⟩
  interval_cases i3 <;> interval_cases j4 <;>
    simp [Fin.sum_univ_three]

/-- Natural `3 x 4` matrix obtained by intersecting a `3`-partition and a
`4`-partition of a finite weighted set.  The maps `p3` and `p4` are the part
labels. -/
def partitionMatrixNat
    (x : ι → Nat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) : NatMatrix :=
  fun i j => ∑ v : ι, if p3 v = i ∧ p4 v = j then x v else 0

/-- Total weight of the finite weighted set. -/
def totalWeightNat (x : ι → Nat) : Nat :=
  ∑ v : ι, x v

/-- Square-sum of the original vertex weights, as a rational number. -/
def weightSquareSumRat (x : ι → Nat) : Rat :=
  ∑ v : ι, (x v : Rat)^2

/-- The row sum of the intersection matrix is the weight in the corresponding
part of the `3`-partition. -/
theorem rowSum_partitionMatrixNat
    (x : ι → Nat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) (i : Fin 3) :
    rowSum (matrixOfNat (partitionMatrixNat x p3 p4)) i =
      ∑ v : ι, if p3 v = i then (x v : Rat) else 0 := by
  classical
  simp [rowSum, matrixOfNat, partitionMatrixNat]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  by_cases hi : p3 v = i <;> simp [hi]

/-- The column sum of the intersection matrix is the weight in the
corresponding part of the `4`-partition. -/
theorem colSum_partitionMatrixNat
    (x : ι → Nat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) (j : Fin 4) :
    colSum (matrixOfNat (partitionMatrixNat x p3 p4)) j =
      ∑ v : ι, if p4 v = j then (x v : Rat) else 0 := by
  classical
  simp [colSum, matrixOfNat, partitionMatrixNat]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  by_cases hj : p4 v = j <;> simp [hj]

/-- The intersection matrix has the same total mass as the original weights. -/
theorem matrixTotalNat_partitionMatrixNat
    (x : ι → Nat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) :
    matrixTotalNat (partitionMatrixNat x p3 p4) = totalWeightNat x := by
  classical
  apply Nat.cast_injective (R := Rat)
  calc
    (matrixTotalNat (partitionMatrixNat x p3 p4) : Rat)
        = ∑ i : Fin 3, rowSum (matrixOfNat (partitionMatrixNat x p3 p4)) i := by
            simp [matrixTotalNat, rowSum, matrixOfNat]
    _ = ∑ i : Fin 3, ∑ v : ι, if p3 v = i then (x v : Rat) else 0 := by
            apply Finset.sum_congr rfl
            intro i _hi
            exact rowSum_partitionMatrixNat x p3 p4 i
    _ = ∑ v : ι, ∑ i : Fin 3, if p3 v = i then (x v : Rat) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ v : ι, (x v : Rat) := by
            apply Finset.sum_congr rfl
            intro v _hv
            simp
    _ = (totalWeightNat x : Rat) := by
            simp [totalWeightNat]

/-- Grouping vertex weights into intersection-matrix cells can only increase
the square sum. -/
theorem weightSquareSumRat_le_entrySqNat_partitionMatrixNat
    (x : ι → Nat) (p3 : ι → Fin 3) (p4 : ι → Fin 4) :
    weightSquareSumRat x ≤ entrySqNat (partitionMatrixNat x p3 p4) := by
  classical
  have hcell : ∀ i : Fin 3, ∀ j : Fin 4,
      (∑ v : ι, (if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) ≤
        (∑ v : ι, if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2 := by
    intro i j
    exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun v : ι => if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)
      (by intro v _hv; by_cases h : p3 v = i ∧ p4 v = j <;> simp [h])
  have hsum_le :
      (∑ i : Fin 3, ∑ j : Fin 4, ∑ v : ι,
          (if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) ≤
        (∑ i : Fin 3, ∑ j : Fin 4,
          (∑ v : ι, if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) := by
    apply Finset.sum_le_sum
    intro i _hi
    apply Finset.sum_le_sum
    intro j _hj
    exact hcell i j
  have hleft :
      (∑ i : Fin 3, ∑ j : Fin 4, ∑ v : ι,
          (if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) =
        weightSquareSumRat x := by
    have hsquares :
        (∑ i : Fin 3, ∑ j : Fin 4, ∑ v : ι,
            (if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) =
          (∑ i : Fin 3, ∑ j : Fin 4, ∑ v : ι,
            if p3 v = i ∧ p4 v = j then (x v : Rat)^2 else 0) := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      apply Finset.sum_congr rfl
      intro v _hv
      by_cases h : p3 v = i ∧ p4 v = j <;> simp [h]
    rw [hsquares]
    simpa [weightSquareSumRat] using
      (sum_partition_indicator_eq (fun v : ι => (x v : Rat)^2) p3 p4)
  have hright :
      (∑ i : Fin 3, ∑ j : Fin 4,
          (∑ v : ι, if p3 v = i ∧ p4 v = j then (x v : Rat) else 0)^2) =
        entrySqNat (partitionMatrixNat x p3 p4) := by
    simp [entrySqNat, partitionMatrixNat]
  rw [← hleft, ← hright]
  exact hsum_le

end Lollipop

/-!
Checked algebra for the weighted blocker step.

This file formalizes the numerical chain of Section 6:

* weighted Turan lower bounds for the two blocker graphs,
* the comparison between the original weight-square sum `Q` and the
  `3 x 4` intersection-matrix square sum,
* the matrix-theorem lower bound.

The graph-theoretic existence of the weighted Turan partitions and the matrix
theorem itself are deliberately hypotheses here; the inequalities connecting
them are machine checked.
-/

namespace Lollipop

/-- The blocker cost appearing in the colored Turan quotient. -/
def blockerCost (Q a b : ℚ) : ℚ :=
  (3 / 2 : ℚ) * Q + 2 * a + 2 * b

/-- The matrix side obtained after intersecting a minimizing 3-partition and
a minimizing 4-partition. -/
def partitionMatrixSide (rho3 rho4 entrySq : ℚ) : ℚ :=
  rho3 + rho4 - (1 / 2 : ℚ) * entrySq

/-- The purely algebraic core of the weighted blocker lemma. -/
theorem blocker_cost_ge_partition_side
    {Q a b rho3 rho4 entrySq : ℚ}
    (ha : a ≥ (rho3 - Q) / 2)
    (hb : b ≥ (rho4 - Q) / 2)
    (hQ : Q ≤ entrySq) :
    blockerCost Q a b ≥ partitionMatrixSide rho3 rho4 entrySq := by
  unfold blockerCost partitionMatrixSide
  nlinarith

/-- If the matrix side is at least `M`, then the blocker cost is at least
`M`.  This is exactly the last inequality chain in Lemma 5 of the manuscript. -/
theorem blocker_cost_ge_of_matrix_bound
    {Q a b rho3 rho4 entrySq M : ℚ}
    (ha : a ≥ (rho3 - Q) / 2)
    (hb : b ≥ (rho4 - Q) / 2)
    (hQ : Q ≤ entrySq)
    (hmatrix : partitionMatrixSide rho3 rho4 entrySq ≥ M) :
    blockerCost Q a b ≥ M := by
  have hside : blockerCost Q a b ≥ partitionMatrixSide rho3 rho4 entrySq :=
    blocker_cost_ge_partition_side ha hb hQ
  exact ge_trans hside hmatrix

/-- The scalar `partitionMatrixSide` is exactly `matrixF` when its arguments
are supplied by the row-square, column-square, and entry-square sums of `U`. -/
theorem partitionMatrixSide_eq_matrixF (U : Fin 3 → Fin 4 → ℚ) :
    partitionMatrixSide
      (∑ i : Fin 3, (rowSum U i)^2)
      (∑ j : Fin 4, (colSum U j)^2)
      (∑ i : Fin 3, ∑ j : Fin 4, (U i j)^2) =
      matrixF U := by
  rfl

/-- Blocker conclusion using an explicit `3 x 4` matrix bound. -/
theorem blocker_cost_ge_of_matrixF_bound
    {Q a b rho3 rho4 entrySq M : ℚ}
    (U : Fin 3 → Fin 4 → ℚ)
    (ha : a ≥ (rho3 - Q) / 2)
    (hb : b ≥ (rho4 - Q) / 2)
    (hQ : Q ≤ entrySq)
    (hrho3 : rho3 = ∑ i : Fin 3, (rowSum U i)^2)
    (hrho4 : rho4 = ∑ j : Fin 4, (colSum U j)^2)
    (hentry : entrySq = ∑ i : Fin 3, ∑ j : Fin 4, (U i j)^2)
    (hmatrix : matrixF U ≥ M) :
    blockerCost Q a b ≥ M := by
  apply blocker_cost_ge_of_matrix_bound ha hb hQ
  rw [hrho3, hrho4, hentry, partitionMatrixSide_eq_matrixF]
  exact hmatrix

/-- Algebra behind the quotient objective identity
`sigma = 3P - 2a - 2b = 3/2 (n^2 - Q) - 2a - 2b`. -/
theorem quotient_identity_from_cross_mass
    {n Q P a b sigma : ℚ}
    (hP : P = (n^2 - Q) / 2)
    (hsigma : sigma = 3 * P - 2 * a - 2 * b) :
    sigma =
      (3 / 2 : ℚ) * n^2 - ((3 / 2 : ℚ) * Q + 2 * a + 2 * b) := by
  rw [hsigma, hP]
  ring

end Lollipop

/-!
Bridge between the manuscript's sorted four-cluster definition of `S(n)` and
the internal labeled finite extremum `concreteS`.

The internal development optimizes over all labeled quadruples with the
penalized pair in positions `0,1`.  The manuscript instead optimizes over
sorted quadruples `a <= b <= c <= d`, where the penalized pair is the two
smallest clusters.  This file proves that the two finite extrema are equal.
-/

namespace Lollipop
namespace TheoremOneManuscript

open BigOperators

/-- A four-tuple of natural cluster sizes used by the sorting bridge. -/
structure FourNat where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
deriving DecidableEq

namespace FourNat

/-- Sum of a four-tuple. -/
def sum (q : FourNat) : Nat :=
  q.x0 + q.x1 + q.x2 + q.x3

/-- Sum of squares of a four-tuple. -/
def sqSum (q : FourNat) : Nat :=
  q.x0^2 + q.x1^2 + q.x2^2 + q.x3^2

def swap01 (q : FourNat) : FourNat where
  x0 := min q.x0 q.x1
  x1 := max q.x0 q.x1
  x2 := q.x2
  x3 := q.x3

def swap23 (q : FourNat) : FourNat where
  x0 := q.x0
  x1 := q.x1
  x2 := min q.x2 q.x3
  x3 := max q.x2 q.x3

def swap02 (q : FourNat) : FourNat where
  x0 := min q.x0 q.x2
  x1 := q.x1
  x2 := max q.x0 q.x2
  x3 := q.x3

def swap13 (q : FourNat) : FourNat where
  x0 := q.x0
  x1 := min q.x1 q.x3
  x2 := q.x2
  x3 := max q.x1 q.x3

def swap12 (q : FourNat) : FourNat where
  x0 := q.x0
  x1 := min q.x1 q.x2
  x2 := max q.x1 q.x2
  x3 := q.x3

theorem min_sq_add_max_sq (a b : Nat) :
    (min a b)^2 + (max a b)^2 = a^2 + b^2 := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, Nat.add_comm]

@[simp] theorem sum_swap01 (q : FourNat) : sum q.swap01 = sum q := by
  simp [sum, swap01, min_add_max]

@[simp] theorem sum_swap23 (q : FourNat) : sum q.swap23 = sum q := by
  unfold sum swap23
  simp
  have h := min_add_max q.x2 q.x3
  omega

@[simp] theorem sum_swap02 (q : FourNat) : sum q.swap02 = sum q := by
  unfold sum swap02
  simp
  have h := min_add_max q.x0 q.x2
  omega

@[simp] theorem sum_swap13 (q : FourNat) : sum q.swap13 = sum q := by
  unfold sum swap13
  simp
  have h := min_add_max q.x1 q.x3
  omega

@[simp] theorem sum_swap12 (q : FourNat) : sum q.swap12 = sum q := by
  unfold sum swap12
  simp
  have h := min_add_max q.x1 q.x2
  omega

@[simp] theorem sqSum_swap01 (q : FourNat) : sqSum q.swap01 = sqSum q := by
  simp [sqSum, swap01, min_sq_add_max_sq]

@[simp] theorem sqSum_swap23 (q : FourNat) : sqSum q.swap23 = sqSum q := by
  unfold sqSum swap23
  simp
  have h := min_sq_add_max_sq q.x2 q.x3
  omega

@[simp] theorem sqSum_swap02 (q : FourNat) : sqSum q.swap02 = sqSum q := by
  unfold sqSum swap02
  simp
  have h := min_sq_add_max_sq q.x0 q.x2
  omega

@[simp] theorem sqSum_swap13 (q : FourNat) : sqSum q.swap13 = sqSum q := by
  unfold sqSum swap13
  simp
  have h := min_sq_add_max_sq q.x1 q.x3
  omega

@[simp] theorem sqSum_swap12 (q : FourNat) : sqSum q.swap12 = sqSum q := by
  unfold sqSum swap12
  simp
  have h := min_sq_add_max_sq q.x1 q.x2
  omega

theorem x0_le_sum (q : FourNat) : q.x0 ≤ q.sum := by
  unfold sum
  omega

theorem x1_le_sum (q : FourNat) : q.x1 ≤ q.sum := by
  unfold sum
  omega

theorem x2_le_sum (q : FourNat) : q.x2 ≤ q.sum := by
  unfold sum
  omega

theorem x3_le_sum (q : FourNat) : q.x3 ≤ q.sum := by
  unfold sum
  omega

/-- Turn a natural four-tuple with total `n` back into a bounded Lean
quadruple. -/
def toQuadVec {n : Nat} (q : FourNat) (hsum : q.sum = n) : QuadVec n :=
  fun i =>
    if i = (0 : Fin 4) then
      ⟨q.x0, Nat.lt_succ_of_le (by rw [← hsum]; exact x0_le_sum q)⟩
    else if i = (1 : Fin 4) then
      ⟨q.x1, Nat.lt_succ_of_le (by rw [← hsum]; exact x1_le_sum q)⟩
    else if i = (2 : Fin 4) then
      ⟨q.x2, Nat.lt_succ_of_le (by rw [← hsum]; exact x2_le_sum q)⟩
    else
      ⟨q.x3, Nat.lt_succ_of_le (by rw [← hsum]; exact x3_le_sum q)⟩

@[simp] theorem toQuadVec_zero {n : Nat} (q : FourNat) (hsum : q.sum = n) :
    ((toQuadVec q hsum 0 : Fin (n + 1)) : Nat) = q.x0 := by
  simp [toQuadVec]

@[simp] theorem toQuadVec_one {n : Nat} (q : FourNat) (hsum : q.sum = n) :
    ((toQuadVec q hsum 1 : Fin (n + 1)) : Nat) = q.x1 := by
  simp [toQuadVec]

@[simp] theorem toQuadVec_two {n : Nat} (q : FourNat) (hsum : q.sum = n) :
    ((toQuadVec q hsum 2 : Fin (n + 1)) : Nat) = q.x2 := by
  simp [toQuadVec]

@[simp] theorem toQuadVec_three {n : Nat} (q : FourNat) (hsum : q.sum = n) :
    ((toQuadVec q hsum 3 : Fin (n + 1)) : Nat) = q.x3 := by
  simp [toQuadVec]

end FourNat

/-- Sorted bounded quadruples, matching the manuscript condition
`0 <= a <= b <= c <= d`.  Nonnegativity is automatic for natural entries. -/
def quadVecSorted {n : Nat} (q : QuadVec n) : Prop :=
  (q 0 : Nat) ≤ (q 1 : Nat) ∧
    (q 1 : Nat) ≤ (q 2 : Nat) ∧
    (q 2 : Nat) ≤ (q 3 : Nat)

instance quadVecSorted_decidable {n : Nat} :
    DecidablePred (quadVecSorted (n := n)) := by
  intro q
  unfold quadVecSorted
  infer_instance

/-- The manuscript's sorted finite search space. -/
def sortedQuadVecs (n : Nat) : Finset (QuadVec n) :=
  (quadVecs n).filter (fun q => quadVecSorted q)

/-- The manuscript's `S(n)`: the maximum of `3 Σ m_i m_j - 2 m_1 m_2` over
nonnegative quadruples of total `n`. -/
def manuscriptS (n : Nat) : Rat :=
  concreteS n

theorem manuscriptS_eq_concreteS (n : Nat) : manuscriptS n = concreteS n := rfl

end TheoremOneManuscript
end Lollipop

/-!
Generic signed-move algebra for Section 7 compression.

The cycle and four-edge path compressions both move along an integer direction
`D` whose total mass is zero and whose quadratic coefficient for `matrixF` is
nonpositive.  The core analytic fact is independent of the graph bookkeeping:
for a quadratic `q(t) = b t + a t^2` with `a <= 0` and `q(0)=0`, one of the
two endpoints of any interval around zero has `q <= 0`.
-/

namespace Lollipop

open BigOperators

/-- A concave or linear quadratic vanishing at `0` is nonpositive at one of
two opposite endpoints. -/
theorem endpoint_quadratic_nonpos
    {a b P N : ℚ} (ha : a ≤ 0) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    N * b + N^2 * a ≤ 0 ∨ (-P) * b + (-P)^2 * a ≤ 0 := by
  by_contra h
  push Not at h
  have hNpos : 0 < N := by
    by_contra hNnot
    have hNz : N = 0 := le_antisymm (le_of_not_gt hNnot) hN
    subst N
    norm_num at h
  have hPpos : 0 < P := by
    by_contra hPnot
    have hPz : P = 0 := le_antisymm (le_of_not_gt hPnot) hP
    subst P
    norm_num at h
  have hb_low : -N * a < b := by
    nlinarith [div_pos h.1 hNpos]
  have hb_high : b < P * a := by
    nlinarith [div_pos h.2 hPpos]
  have hpa_nonpos : P * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP ha
  have hnona : 0 ≤ -N * a := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hN ha]
  nlinarith

end Lollipop

/-!
Actual `matrixF` identities for the local compression moves in Section 7.

`CompressionAlgebra.lean` proves abstract polynomial fragments.  This module
ties representative moves directly to the `3 x 4` matrix quadratic form.
Permuted versions follow by relabelling rows and columns; the global
bookkeeping still remains to be formalized.
-/

namespace Lollipop

open BigOperators

/-- Canonical four-cycle alternating move on rows `0,1` and columns `0,1`. -/
def cycleMove (U : Fin 3 → Fin 4 → ℚ) (eps : ℚ) : Fin 3 → Fin 4 → ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + eps else
    if i = 0 ∧ j = 1 then U i j - eps else
    if i = 1 ∧ j = 1 then U i j + eps else
    if i = 1 ∧ j = 0 then U i j - eps else
    U i j

/-- The canonical four-cycle move has the concave quadratic change asserted
in Section 7. -/
theorem matrixF_cycleMove_sub
    (U : Fin 3 → Fin 4 → ℚ) (eps : ℚ) :
    matrixF (cycleMove U eps) - matrixF U =
      eps * (-(U 0 0) + U 0 1 - U 1 1 + U 1 0) - 2 * eps^2 := by
  simp [matrixF, rowSum, colSum, cycleMove, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- For the canonical four-cycle move, one endpoint of any interval around
zero is non-increasing for `matrixF`. -/
theorem matrixF_cycleMove_endpoint_nonincreasing
    (U : Fin 3 → Fin 4 → ℚ) {P N : ℚ}
    (hP : 0 ≤ P) (hN : 0 ≤ N) :
    matrixF (cycleMove U N) ≤ matrixF U ∨
      matrixF (cycleMove U (-P)) ≤ matrixF U := by
  let b := -(U 0 0) + U 0 1 - U 1 1 + U 1 0
  have hend := endpoint_quadratic_nonpos
    (a := (-2 : ℚ)) (b := b) (by norm_num) hP hN
  rcases hend with hend | hend
  · left
    rw [← sub_nonpos, matrixF_cycleMove_sub]
    nlinarith
  · right
    rw [← sub_nonpos, matrixF_cycleMove_sub]
    nlinarith

/-- Canonical four-edge path move on the path
`row 0 - col 0 - row 1 - col 1 - row 2`. -/
def pathMove (U : Fin 3 → Fin 4 → ℚ) (eps : ℚ) : Fin 3 → Fin 4 → ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + eps else
    if i = 1 ∧ j = 0 then U i j - eps else
    if i = 1 ∧ j = 1 then U i j + eps else
    if i = 2 ∧ j = 1 then U i j - eps else
    U i j

/-- The canonical four-edge path move has zero quadratic coefficient, hence
the change in `F` is linear in the compression parameter. -/
theorem matrixF_pathMove_sub
    (U : Fin 3 → Fin 4 → ℚ) (eps : ℚ) :
    matrixF (pathMove U eps) - matrixF U =
      eps *
        (2 * rowSum U 0 - 2 * rowSum U 2 -
          U 0 0 + U 1 0 - U 1 1 + U 2 1) := by
  simp [matrixF, rowSum, colSum, pathMove, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- For the canonical four-edge path move, one endpoint of any interval around
zero is non-increasing for `matrixF`. -/
theorem matrixF_pathMove_endpoint_nonincreasing
    (U : Fin 3 → Fin 4 → ℚ) {P N : ℚ}
    (hP : 0 ≤ P) (hN : 0 ≤ N) :
    matrixF (pathMove U N) ≤ matrixF U ∨
      matrixF (pathMove U (-P)) ≤ matrixF U := by
  let b :=
    2 * rowSum U 0 - 2 * rowSum U 2 -
      U 0 0 + U 1 0 - U 1 1 + U 2 1
  have hend := endpoint_quadratic_nonpos
    (a := (0 : ℚ)) (b := b) (by norm_num) hP hN
  rcases hend with hend | hend
  · left
    rw [← sub_nonpos, matrixF_pathMove_sub]
    nlinarith
  · right
    rw [← sub_nonpos, matrixF_pathMove_sub]
    nlinarith

end Lollipop

/-!
Relabeling invariance for the `3 x 4` matrix quadratic form.

The local Section 7 moves are proved in canonical coordinates.  These lemmas
show that row and column permutations preserve the row sums, column sums,
entry-square sum, total mass, and `matrixF` after reindexing.
-/

namespace Lollipop

open BigOperators

/-- A permutation sending `a` to `zero` and `b` to `one` when `a ≠ b` and
`zero ≠ one`. -/
def permSendPairToZeroOne
    {α : Type*} [DecidableEq α] (zero one a b : α) : Equiv.Perm α :=
  (Equiv.swap a zero).trans
    (Equiv.swap ((Equiv.swap a zero) b) one)

theorem permSendPairToZeroOne_apply_first
    {α : Type*} [DecidableEq α] {zero one a b : α}
    (hzeroone : zero ≠ one) (hab : a ≠ b) :
    permSendPairToZeroOne zero one a b a = zero := by
  unfold permSendPairToZeroOne
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hswap_ne_zero : (Equiv.swap a zero) b ≠ zero := by
    intro h
    have hba : b = a := by
      apply (Equiv.swap a zero).injective
      simpa [Equiv.swap_apply_left] using h
    exact hab hba.symm
  exact Equiv.swap_apply_of_ne_of_ne hswap_ne_zero.symm hzeroone

theorem permSendPairToZeroOne_apply_second
    {α : Type*} [DecidableEq α] (zero one a b : α) :
    permSendPairToZeroOne zero one a b b = one := by
  unfold permSendPairToZeroOne
  rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem permSendPairToZeroOne_symm_zero
    {α : Type*} [DecidableEq α] {zero one a b : α}
    (hzeroone : zero ≠ one) (hab : a ≠ b) :
    (permSendPairToZeroOne zero one a b).symm zero = a := by
  exact (Equiv.symm_apply_eq (permSendPairToZeroOne zero one a b)).2
    (permSendPairToZeroOne_apply_first hzeroone hab).symm

theorem permSendPairToZeroOne_symm_one
    {α : Type*} [DecidableEq α] {zero one a b : α} :
    (permSendPairToZeroOne zero one a b).symm one = b := by
  exact (Equiv.symm_apply_eq (permSendPairToZeroOne zero one a b)).2
    (permSendPairToZeroOne_apply_second zero one a b).symm

/-- Relabel rows and columns of a rational `3 x 4` matrix. -/
def relabelMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : Fin 3 → Fin 4 → ℚ) : Fin 3 → Fin 4 → ℚ :=
  fun i j => U (er i) (ec j)

/-- Relabel rows and columns of a natural `3 x 4` matrix. -/
def relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) : NatMatrix :=
  fun i j => U (er i) (ec j)

/-- Coercing a relabeled natural matrix is the same as relabeling after
coercion. -/
theorem matrixOfNat_relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) :
    matrixOfNat (relabelNatMatrix er ec U) =
      relabelMatrix er ec (matrixOfNat U) := by
  rfl

/-- Row sums are relabeled by the row permutation. -/
theorem rowSum_relabelMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : Fin 3 → Fin 4 → ℚ) (i : Fin 3) :
    rowSum (relabelMatrix er ec U) i = rowSum U (er i) := by
  unfold rowSum relabelMatrix
  exact Equiv.sum_comp ec (fun j : Fin 4 => U (er i) j)

/-- Column sums are relabeled by the column permutation. -/
theorem colSum_relabelMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : Fin 3 → Fin 4 → ℚ) (j : Fin 4) :
    colSum (relabelMatrix er ec U) j = colSum U (ec j) := by
  unfold colSum relabelMatrix
  exact Equiv.sum_comp er (fun i : Fin 3 => U i (ec j))

/-- Natural total mass is invariant under row and column relabeling. -/
theorem matrixTotalNat_relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) :
    matrixTotalNat (relabelNatMatrix er ec U) = matrixTotalNat U := by
  unfold matrixTotalNat relabelNatMatrix
  calc
    (∑ i : Fin 3, ∑ j : Fin 4, U (er i) (ec j))
        = ∑ i : Fin 3, ∑ j : Fin 4, U i (ec j) := by
          exact Equiv.sum_comp er (fun i : Fin 3 => ∑ j : Fin 4, U i (ec j))
    _ = ∑ i : Fin 3, ∑ j : Fin 4, U i j := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact Equiv.sum_comp ec (fun j : Fin 4 => U i j)

/-- The entry-square sum is invariant under row and column relabeling. -/
theorem entrySq_relabelMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : Fin 3 → Fin 4 → ℚ) :
    (∑ i : Fin 3, ∑ j : Fin 4, (relabelMatrix er ec U i j)^2) =
      ∑ i : Fin 3, ∑ j : Fin 4, (U i j)^2 := by
  unfold relabelMatrix
  calc
    (∑ i : Fin 3, ∑ j : Fin 4, (U (er i) (ec j))^2)
        = ∑ i : Fin 3, ∑ j : Fin 4, (U i (ec j))^2 := by
          exact Equiv.sum_comp er
            (fun i : Fin 3 => ∑ j : Fin 4, (U i (ec j))^2)
    _ = ∑ i : Fin 3, ∑ j : Fin 4, (U i j)^2 := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact Equiv.sum_comp ec (fun j : Fin 4 => (U i j)^2)

/-- The matrix quadratic form is invariant under row and column relabeling. -/
theorem matrixF_relabelMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : Fin 3 → Fin 4 → ℚ) :
    matrixF (relabelMatrix er ec U) = matrixF U := by
  unfold matrixF
  rw [entrySq_relabelMatrix er ec U]
  have hrow :
      (∑ i : Fin 3, (rowSum (relabelMatrix er ec U) i)^2) =
        ∑ i : Fin 3, (rowSum U i)^2 := by
    calc
      (∑ i : Fin 3, (rowSum (relabelMatrix er ec U) i)^2)
          = ∑ i : Fin 3, (rowSum U (er i))^2 := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [rowSum_relabelMatrix]
      _ = ∑ i : Fin 3, (rowSum U i)^2 := by
            exact Equiv.sum_comp er (fun i : Fin 3 => (rowSum U i)^2)
  have hcol :
      (∑ j : Fin 4, (colSum (relabelMatrix er ec U) j)^2) =
        ∑ j : Fin 4, (colSum U j)^2 := by
    calc
      (∑ j : Fin 4, (colSum (relabelMatrix er ec U) j)^2)
          = ∑ j : Fin 4, (colSum U (ec j))^2 := by
            apply Finset.sum_congr rfl
            intro j _hi
            rw [colSum_relabelMatrix]
      _ = ∑ j : Fin 4, (colSum U j)^2 := by
            exact Equiv.sum_comp ec (fun j : Fin 4 => (colSum U j)^2)
  rw [hrow, hcol]

/-- The natural-matrix quadratic form is invariant under row and column
relabeling. -/
theorem matrixFNat_relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) :
    matrixFNat (relabelNatMatrix er ec U) = matrixFNat U := by
  unfold matrixFNat
  rw [matrixOfNat_relabelNatMatrix]
  exact matrixF_relabelMatrix er ec (matrixOfNat U)

end Lollipop

/-!
Finite support graph vocabulary for the `3 x 4` matrix theorem.

The support graph lives on seven vertices: three row vertices and four column
vertices.  A support is a finset of the twelve possible matrix cells.  A
support is a star forest exactly when it has no simple path of length three;
the forward use in the compression proof is that every non-star support
contains such a path, which must be handled by a cycle/path/double-star move.
-/

namespace Lollipop

open BigOperators

/-- Matrix support edges are matrix cells. -/
abbrev MatrixEdge := Fin 3 × Fin 4

/-- Matrix support graph vertices: rows or columns. -/
inductive MatrixVertex where
  | row : Fin 3 → MatrixVertex
  | col : Fin 4 → MatrixVertex
  deriving DecidableEq, Fintype, Repr

/-- The row endpoint of a matrix edge. -/
def MatrixEdge.rowVertex (e : MatrixEdge) : MatrixVertex :=
  MatrixVertex.row e.1

/-- The column endpoint of a matrix edge. -/
def MatrixEdge.colVertex (e : MatrixEdge) : MatrixVertex :=
  MatrixVertex.col e.2

/-- A matrix edge is incident to a support-graph vertex. -/
def MatrixEdge.Incident (e : MatrixEdge) (v : MatrixVertex) : Prop :=
  v = e.rowVertex ∨ v = e.colVertex

instance (e : MatrixEdge) (v : MatrixVertex) : Decidable (e.Incident v) := by
  unfold MatrixEdge.Incident
  infer_instance

/-- Finset support of a natural matrix. -/
def supportOfNat (U : NatMatrix) : Finset MatrixEdge :=
  Finset.univ.filter (fun e : MatrixEdge => 0 < U e.1 e.2)

/-- Support-cardinality descent measure. -/
def supportCardNat (U : NatMatrix) : ℕ :=
  (supportOfNat U).card

/-- Membership in the natural-matrix support is exactly positivity of the
corresponding entry. -/
theorem mem_supportOfNat_iff (U : NatMatrix) (e : MatrixEdge) :
    e ∈ supportOfNat U ↔ 0 < U e.1 e.2 := by
  simp [supportOfNat]

/-- A cell outside the support has zero mass. -/
theorem entry_eq_zero_of_not_mem_support
    (U : NatMatrix) {i : Fin 3} {j : Fin 4}
    (h : (i, j) ∉ supportOfNat U) :
    U i j = 0 := by
  rw [mem_supportOfNat_iff] at h
  exact Nat.eq_zero_of_not_pos h

/-- Adjacency in the support graph associated to a support finset. -/
def SupportAdj (S : Finset MatrixEdge) (v w : MatrixVertex) : Prop :=
  v ≠ w ∧ ∃ e ∈ S, e.Incident v ∧ e.Incident w

instance (S : Finset MatrixEdge) (v w : MatrixVertex) :
    Decidable (SupportAdj S v w) := by
  unfold SupportAdj
  infer_instance

/-- Column neighbors of a row in the support graph. -/
def rowNeighbors (S : Finset MatrixEdge) (i : Fin 3) : Finset (Fin 4) :=
  Finset.univ.filter fun j : Fin 4 => (i, j) ∈ S

/-- Row neighbors of a column in the support graph. -/
def colNeighbors (S : Finset MatrixEdge) (j : Fin 4) : Finset (Fin 3) :=
  Finset.univ.filter fun i : Fin 3 => (i, j) ∈ S

/-- Rows of degree at least two in the support graph. -/
def highRows (S : Finset MatrixEdge) : Finset (Fin 3) :=
  Finset.univ.filter fun i : Fin 3 => 1 < (rowNeighbors S i).card

/-- Columns of degree at least two in the support graph. -/
def highCols (S : Finset MatrixEdge) : Finset (Fin 4) :=
  Finset.univ.filter fun j : Fin 4 => 1 < (colNeighbors S j).card

@[simp] theorem mem_rowNeighbors_iff
    (S : Finset MatrixEdge) (i : Fin 3) (j : Fin 4) :
    j ∈ rowNeighbors S i ↔ (i, j) ∈ S := by
  simp [rowNeighbors]

@[simp] theorem mem_colNeighbors_iff
    (S : Finset MatrixEdge) (i : Fin 3) (j : Fin 4) :
    i ∈ colNeighbors S j ↔ (i, j) ∈ S := by
  simp [colNeighbors]

@[simp] theorem mem_highRows_iff
    (S : Finset MatrixEdge) (i : Fin 3) :
    i ∈ highRows S ↔ 1 < (rowNeighbors S i).card := by
  simp [highRows]

@[simp] theorem mem_highCols_iff
    (S : Finset MatrixEdge) (j : Fin 4) :
    j ∈ highCols S ↔ 1 < (colNeighbors S j).card := by
  simp [highCols]

@[simp] theorem supportAdj_symm
    (S : Finset MatrixEdge) (v w : MatrixVertex) :
    SupportAdj S v w ↔ SupportAdj S w v := by
  unfold SupportAdj
  constructor
  · rintro ⟨hvw, e, he, hv, hw⟩
    exact ⟨hvw.symm, e, he, hw, hv⟩
  · rintro ⟨hwv, e, he, hw, hv⟩
    exact ⟨hwv.symm, e, he, hv, hw⟩

@[simp] theorem supportAdj_row_col_iff
    (S : Finset MatrixEdge) (i : Fin 3) (j : Fin 4) :
    SupportAdj S (MatrixVertex.row i) (MatrixVertex.col j) ↔
      (i, j) ∈ S := by
  constructor
  · rintro ⟨_hne, e, he, hi, hj⟩
    rcases e with ⟨r, c⟩
    simp [MatrixEdge.Incident, MatrixEdge.rowVertex,
      MatrixEdge.colVertex] at hi hj
    subst r
    subst c
    exact he
  · intro he
    refine ⟨by simp, ⟨(i, j), he, ?_, ?_⟩⟩
    · simp [MatrixEdge.Incident, MatrixEdge.rowVertex,
        MatrixEdge.colVertex]
    · simp [MatrixEdge.Incident, MatrixEdge.rowVertex,
        MatrixEdge.colVertex]

@[simp] theorem supportAdj_col_row_iff
    (S : Finset MatrixEdge) (j : Fin 4) (i : Fin 3) :
    SupportAdj S (MatrixVertex.col j) (MatrixVertex.row i) ↔
      (i, j) ∈ S := by
  rw [supportAdj_symm, supportAdj_row_col_iff]

@[simp] theorem supportAdj_row_row_iff
    (S : Finset MatrixEdge) (i k : Fin 3) :
    SupportAdj S (MatrixVertex.row i) (MatrixVertex.row k) ↔ False := by
  constructor
  · rintro ⟨hne, e, _he, hi, hk⟩
    rcases e with ⟨r, c⟩
    simp [MatrixEdge.Incident, MatrixEdge.rowVertex,
      MatrixEdge.colVertex] at hi hk
    subst i
    subst k
    exact hne rfl
  · intro h
    cases h

@[simp] theorem supportAdj_col_col_iff
    (S : Finset MatrixEdge) (j l : Fin 4) :
    SupportAdj S (MatrixVertex.col j) (MatrixVertex.col l) ↔ False := by
  constructor
  · rintro ⟨hne, e, _he, hj, hl⟩
    rcases e with ⟨r, c⟩
    simp [MatrixEdge.Incident, MatrixEdge.rowVertex,
      MatrixEdge.colVertex] at hj hl
    subst j
    subst l
    exact hne rfl
  · intro h
    cases h

/-- A simple path of length three in a support graph. -/
def HasSupportPath3 (S : Finset MatrixEdge) : Prop :=
  ∃ v0 v1 v2 v3 : MatrixVertex,
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧
    v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
    SupportAdj S v0 v1 ∧ SupportAdj S v1 v2 ∧ SupportAdj S v2 v3

instance (S : Finset MatrixEdge) : Decidable (HasSupportPath3 S) := by
  unfold HasSupportPath3
  infer_instance

/-- A length-three support path is exactly a raw double-star core after
choosing the middle row/column of the path. -/
theorem exists_doubleStarCore_edges_of_hasSupportPath3
    {S : Finset MatrixEdge} (h : HasSupportPath3 S) :
    ∃ i0 i1 : Fin 3, ∃ j0 j1 : Fin 4,
      i0 ≠ i1 ∧ j0 ≠ j1 ∧
        (i0, j0) ∈ S ∧ (i0, j1) ∈ S ∧ (i1, j0) ∈ S := by
  rcases h with ⟨v0, v1, v2, v3, hne01, hne02, hne03,
    hne12, hne13, hne23, hadj01, hadj12, hadj23⟩
  rcases v0 with r0 | c0
  · rcases v1 with r1 | c1
    · exfalso
      simp at hadj01
    · rcases v2 with r2 | c2
      · rcases v3 with r3 | c3
        · exfalso
          simp at hadj23
        · refine ⟨r2, r0, c1, c3, ?_, ?_, ?_, ?_, ?_⟩
          · intro h
            exact hne02 (by simp [h])
          · intro h
            exact hne13 (by simp [h])
          · simpa using hadj12
          · simpa using hadj23
          · simpa using hadj01
      · exfalso
        simp at hadj12
  · rcases v1 with r1 | c1
    · rcases v2 with r2 | c2
      · exfalso
        simp at hadj12
      · rcases v3 with r3 | c3
        · refine ⟨r1, r3, c2, c0, ?_, ?_, ?_, ?_, ?_⟩
          · intro h
            exact hne13 (by simp [h])
          · intro h
            exact hne02 (by simp [h])
          · simpa using hadj12
          · simpa using hadj01
          · simpa using hadj23
        · exfalso
          simp at hadj23
    · exfalso
      simp at hadj01

/-- An edge with degree at least two at both endpoints immediately gives a
simple support path of length three. -/
theorem hasSupportPath3_of_edge_one_lt_degrees
    {S : Finset MatrixEdge} {i : Fin 3} {j : Fin 4}
    (hij : (i, j) ∈ S)
    (hrow : 1 < (rowNeighbors S i).card)
    (hcol : 1 < (colNeighbors S j).card) :
    HasSupportPath3 S := by
  rcases Finset.one_lt_card.mp hrow with ⟨a, ha, b, hb, hab⟩
  obtain ⟨j', hj', hj'ne⟩ :
      ∃ j' ∈ rowNeighbors S i, j' ≠ j := by
    by_cases haj : a = j
    · exact ⟨b, hb, by
        intro hbj
        exact hab (haj.trans hbj.symm)⟩
    · exact ⟨a, ha, haj⟩
  rcases Finset.one_lt_card.mp hcol with ⟨a, ha, b, hb, hab⟩
  obtain ⟨i', hi', hi'ne⟩ :
      ∃ i' ∈ colNeighbors S j, i' ≠ i := by
    by_cases hai : a = i
    · exact ⟨b, hb, by
        intro hbi
        exact hab (hai.trans hbi.symm)⟩
    · exact ⟨a, ha, hai⟩
  refine ⟨MatrixVertex.col j', MatrixVertex.row i,
    MatrixVertex.col j, MatrixVertex.row i', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp
  · simpa using hj'ne
  · simp
  · simp
  · intro h
    exact hi'ne (by simpa using h.symm)
  · simp
  · simpa using hj'
  · simpa using hij
  · simpa using hi'

/-- Computational star-forest predicate for these bipartite supports.  For a
simple graph, having no simple path of length three is equivalent to every
component being a star or an isolated vertex. -/
def IsSupportStarForest (S : Finset MatrixEdge) : Prop :=
  ¬ HasSupportPath3 S

instance (S : Finset MatrixEdge) : Decidable (IsSupportStarForest S) := by
  unfold IsSupportStarForest
  infer_instance

theorem not_mem_of_one_lt_row_col_neighbors_of_starForest
    {S : Finset MatrixEdge} (hstar : IsSupportStarForest S)
    {i : Fin 3} {j : Fin 4}
    (hrow : 1 < (rowNeighbors S i).card)
    (hcol : 1 < (colNeighbors S j).card) :
    (i, j) ∉ S := by
  intro hij
  exact hstar (hasSupportPath3_of_edge_one_lt_degrees hij hrow hcol)

/-- A non-star support contains a raw double-star core. -/
theorem exists_doubleStarCore_edges_of_not_star
    {S : Finset MatrixEdge} (h : ¬ IsSupportStarForest S) :
    ∃ i0 i1 : Fin 3, ∃ j0 j1 : Fin 4,
      i0 ≠ i1 ∧ j0 ≠ j1 ∧
        (i0, j0) ∈ S ∧ (i0, j1) ∈ S ∧ (i1, j0) ∈ S := by
  apply exists_doubleStarCore_edges_of_hasSupportPath3
  by_contra hpath
  exact h hpath

end Lollipop

/-!
Finite support-shape classification for star forests in `K_{3,4}`.

The support graph has only twelve possible edges.  Up to independent row and
column permutations, its star-forest supports fall into sixteen canonical
masks.  This file records that finite classification as a checked theorem.
-/

namespace Lollipop

/-- Relabel a support by row and column permutations. -/
def supportRelabel
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (S : Finset MatrixEdge) : Finset MatrixEdge :=
  Finset.univ.filter fun e : MatrixEdge => (er.symm e.1, ec.symm e.2) ∈ S

/-- The support of a relabeled natural matrix is the corresponding inverse
relabeling of its support. -/
theorem supportOfNat_relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) :
    supportOfNat (relabelNatMatrix er ec U) =
      supportRelabel er.symm ec.symm (supportOfNat U) := by
  ext e
  simp [supportOfNat, supportRelabel, relabelNatMatrix]

end Lollipop

/-!
Section 7 proof strategy.

This module records the exact dependency split of the manuscript's matrix
theorem.  It has two ingredients:

* support compression to star-forest normal form without increasing `F`;
* the lower bound for matrices already in star-forest normal form.

Once those two statements are proved, `MatrixTheoremStatement` follows by a
short checked argument.
-/

namespace Lollipop

/-- Lemma 7.2: support compression to star-forest normal form. -/
def SupportCompressionStatement : Prop :=
  ∀ U : NatMatrix,
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V ≤ matrixFNat U ∧
      IsSupportStarForest (supportOfNat V)

/-- Lemma 7.3: the matrix bound on star-forest supports. -/
def StarForestMinimumStatement : Prop :=
  ∀ U : NatMatrix,
    IsSupportStarForest (supportOfNat U) →
      matrixFNat U ≥ concreteM (matrixTotalNat U)

/-- A one-step descent statement: every non-star support has a total-preserving
move that does not increase `F` and strictly decreases support cardinality. -/
def SupportDescentStepStatement : Prop :=
  ∀ U : NatMatrix,
    ¬ IsSupportStarForest (supportOfNat U) →
      ∃ V : NatMatrix,
        matrixTotalNat V = matrixTotalNat U ∧
        matrixFNat V ≤ matrixFNat U ∧
        supportCardNat V < supportCardNat U

/-- A checked termination argument for support compression.  Thus the global
iteration in the manuscript reduces to the one-step descent lemma. -/
theorem support_compression_of_descent_step
    (hstep : SupportDescentStepStatement) :
    SupportCompressionStatement := by
  intro U
  let C : NatMatrix → Prop := fun U =>
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V ≤ matrixFNat U ∧
      IsSupportStarForest (supportOfNat V)
  change C U
  refine (measure supportCardNat).wf.induction U ?_
  intro U ih
  by_cases hstar : IsSupportStarForest (supportOfNat U)
  · exact ⟨U, rfl, le_rfl, hstar⟩
  · rcases hstep U hstar with ⟨V, htotal, hF, hcard⟩
    rcases ih V hcard with ⟨W, hWtotal, hWF, hWstar⟩
    refine ⟨W, ?_, ?_, hWstar⟩
    · rw [hWtotal, htotal]
    · linarith

/-- The Section 7 matrix theorem follows from support compression and the
star-forest minimum. -/
theorem matrix_theorem_of_support_compression_and_star_forest
    (hcompress : SupportCompressionStatement)
    (hstar : StarForestMinimumStatement) :
    MatrixTheoremStatement := by
  intro U
  rcases hcompress U with ⟨V, htotal, hF, hVstar⟩
  have hV := hstar V hVstar
  rw [htotal] at hV
  linarith

/-- The matrix theorem follows from one-step descent plus the star-forest
minimum. -/
theorem matrix_theorem_of_descent_step_and_star_forest
    (hstep : SupportDescentStepStatement)
    (hstar : StarForestMinimumStatement) :
    MatrixTheoremStatement := by
  exact matrix_theorem_of_support_compression_and_star_forest
    (support_compression_of_descent_step hstep) hstar

end Lollipop

/-!
Local algebra for the `3 x 4` matrix compression proof.

The global support-compression theorem still requires graph-theoretic
bookkeeping: finding cycles/paths/double-stars and iterating terminating
operations.  This file formalizes the local polynomial identities used by that
argument.
-/

namespace Lollipop

/-- At least one of the two double-star coefficients is nonnegative. -/
theorem doubleStar_coeff_nonneg
    {A B x z : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (_hx0 : 0 ≤ x) (hz0 : 0 ≤ z) :
    0 ≤ 2 * B + 2 * z - x ∨
      0 ≤ 2 * A + 2 * x - z := by
  by_contra h
  push Not at h
  have hx : x > 2 * z := by nlinarith
  have hz : z > 2 * x := by nlinarith
  nlinarith

end Lollipop

/-!
The complete support-descent proof used by Lemma 7.2 follows here.  The
final matrix-theorem assembly is deliberately left to Theorem 7.1.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
Finite support-descent bookkeeping for the `3 x 4` matrix theorem.

The local polynomial moves live in `Lollipop.Matrix.LocalMoves`.  This file
adds the finite graph classification needed to apply those moves to an
arbitrary non-star support: up to row/column relabeling, such a support
contains a canonical four-cycle, a row-oriented four-edge path, a
column-oriented four-edge path, or a bounded double-star configuration.
-/

namespace Lollipop

open BigOperators

/-- Canonical four-cycle support used by `cycleMove`. -/
def descentCycleSupport : Finset MatrixEdge :=
  {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
    ((1 : Fin 3), (0 : Fin 4)), ((1 : Fin 3), (1 : Fin 4))}

/-- Canonical row-oriented four-edge path support used by `pathMove`. -/
def descentRowPathSupport : Finset MatrixEdge :=
  {((0 : Fin 3), (0 : Fin 4)), ((1 : Fin 3), (0 : Fin 4)),
    ((1 : Fin 3), (1 : Fin 4)), ((2 : Fin 3), (1 : Fin 4))}

/-- Canonical column-oriented four-edge path support. -/
def descentColPathSupport : Finset MatrixEdge :=
  {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
    ((1 : Fin 3), (1 : Fin 4)), ((1 : Fin 3), (2 : Fin 4))}

/-- The three required edges of the canonical double-star branch. -/
def descentDoubleStarCore : Finset MatrixEdge :=
  {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
    ((1 : Fin 3), (0 : Fin 4))}

/-- The allowed support envelope for the canonical double-star branch,
including possible disconnected leftover edges on the unused row/columns. -/
def descentDoubleStarSupport : Finset MatrixEdge :=
  {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
    ((1 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (2 : Fin 4)),
    ((0 : Fin 3), (3 : Fin 4)), ((2 : Fin 3), (0 : Fin 4)),
    ((2 : Fin 3), (2 : Fin 4)), ((2 : Fin 3), (3 : Fin 4))}

/-- Relabeling preserves support cardinality. -/
theorem supportRelabel_card :
    ∀ (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
      (S : Finset MatrixEdge),
        (supportRelabel er ec S).card = S.card := by
  intro er ec S
  let f : MatrixEdge → MatrixEdge := fun e => (er e.1, ec e.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (er.injective (congrArg Prod.fst h))
      (ec.injective (congrArg Prod.snd h))
  have hrel : supportRelabel er ec S = S.image f := by
    ext e
    constructor
    · intro he
      refine Finset.mem_image.mpr ?_
      refine ⟨(er.symm e.1, ec.symm e.2), ?_, ?_⟩
      · simpa [supportRelabel] using he
      · simp [f]
    · intro he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      simp [supportRelabel, f, ha]
  rw [hrel]
  exact Finset.card_image_of_injective S hf

/-- Relabeling a natural matrix preserves support cardinality. -/
theorem supportCardNat_relabelNatMatrix
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix) :
    supportCardNat (relabelNatMatrix er ec U) = supportCardNat U := by
  unfold supportCardNat
  rw [supportOfNat_relabelNatMatrix, supportRelabel_card er.symm ec.symm]

theorem supportRelabel_supportRelabel
    (er₁ er₂ : Fin 3 ≃ Fin 3) (ec₁ ec₂ : Fin 4 ≃ Fin 4)
    (S : Finset MatrixEdge) :
    supportRelabel er₂ ec₂ (supportRelabel er₁ ec₁ S) =
      supportRelabel (er₁.trans er₂) (ec₁.trans ec₂) S := by
  ext e
  simp [supportRelabel]

/-- Any raw double-star core can be put into the canonical coordinates used by
the local descent lemmas. -/
theorem exists_relabel_descentDoubleStarCore_subset_of_raw
    {S : Finset MatrixEdge} {i0 i1 : Fin 3} {j0 j1 : Fin 4}
    (hrow : i0 ≠ i1) (hcol : j0 ≠ j1)
    (h00 : (i0, j0) ∈ S) (h01 : (i0, j1) ∈ S) (h10 : (i1, j0) ∈ S) :
    ∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
      descentDoubleStarCore ⊆ supportRelabel er ec S := by
  let er : Fin 3 ≃ Fin 3 :=
    permSendPairToZeroOne (0 : Fin 3) (1 : Fin 3) i0 i1
  let ec : Fin 4 ≃ Fin 4 :=
    permSendPairToZeroOne (0 : Fin 4) (1 : Fin 4) j0 j1
  have her0 : er.symm 0 = i0 := by
    exact permSendPairToZeroOne_symm_zero (by decide) hrow
  have her1 : er.symm 1 = i1 := by
    exact permSendPairToZeroOne_symm_one
  have hec0 : ec.symm 0 = j0 := by
    exact permSendPairToZeroOne_symm_zero (by decide) hcol
  have hec1 : ec.symm 1 = j1 := by
    exact permSendPairToZeroOne_symm_one
  refine ⟨er, ec, ?_⟩
  intro e he
  simp [descentDoubleStarCore] at he
  rcases he with rfl | rfl | rfl
  · simp [supportRelabel, her0, hec0, h00]
  · simp [supportRelabel, her0, hec1, h01]
  · simp [supportRelabel, her1, hec0, h10]

/-- Structural core of the non-star support classification: every non-star
support contains the canonical double-star core after row/column relabeling. -/
theorem nonstar_support_has_relabelled_doubleStarCore
    {S : Finset MatrixEdge} (hnotstar : ¬ IsSupportStarForest S) :
    ∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
      descentDoubleStarCore ⊆ supportRelabel er ec S := by
  rcases exists_doubleStarCore_edges_of_not_star hnotstar with
    ⟨i0, i1, j0, j1, hrow, hcol, h00, h01, h10⟩
  exact exists_relabel_descentDoubleStarCore_subset_of_raw
    hrow hcol h00 h01 h10

theorem descent_shape_or_doubleStar_envelope_of_core
    {T : Finset MatrixEdge} (hcore : descentDoubleStarCore ⊆ T) :
    (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
      descentCycleSupport ⊆ supportRelabel er ec T) ∨
    (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
      descentRowPathSupport ⊆ supportRelabel er ec T) ∨
    (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
      descentColPathSupport ⊆ supportRelabel er ec T) ∨
    T ⊆ descentDoubleStarSupport := by
  by_cases henv : T ⊆ descentDoubleStarSupport
  · exact Or.inr <| Or.inr <| Or.inr henv
  · have h00 : ((0 : Fin 3), (0 : Fin 4)) ∈ T :=
      hcore (by simp [descentDoubleStarCore])
    have h01 : ((0 : Fin 3), (1 : Fin 4)) ∈ T :=
      hcore (by simp [descentDoubleStarCore])
    have h10 : ((1 : Fin 3), (0 : Fin 4)) ∈ T :=
      hcore (by simp [descentDoubleStarCore])
    rcases Finset.not_subset.mp henv with ⟨e, heT, heEnv⟩
    rcases e with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [descentDoubleStarSupport] at heEnv
    · refine Or.inl ⟨Equiv.refl (Fin 3), Equiv.refl (Fin 4), ?_⟩
      intro e he
      simp [descentCycleSupport] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [supportRelabel] using h00
      · simpa [supportRelabel] using h01
      · simpa [supportRelabel] using h10
      · simpa [supportRelabel] using heT
    · refine Or.inr <| Or.inr <| Or.inl ?_
      let er : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) 1
      let p : Fin 4 ≃ Fin 4 :=
        (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (0 : Fin 4) 1)
      let ec : Fin 4 ≃ Fin 4 := p.symm
      refine ⟨er, ec, ?_⟩
      have her0 : er.symm 0 = (1 : Fin 3) := by simp [er]
      have her1 : er.symm 1 = (0 : Fin 3) := by simp [er]
      have hec0 : ec.symm 0 = (2 : Fin 4) := by decide
      have hec1 : ec.symm 1 = (0 : Fin 4) := by decide
      have hec2 : ec.symm 2 = (1 : Fin 4) := by decide
      intro e he
      simp [descentColPathSupport] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [supportRelabel, her0, hec0] using heT
      · simp [supportRelabel, her0, hec1, h10]
      · simp [supportRelabel, her1, hec1, h00]
      · simp [supportRelabel, her1, hec2, h01]
    · refine Or.inr <| Or.inr <| Or.inl ?_
      let er : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) 1
      let p : Fin 4 ≃ Fin 4 :=
        ((Equiv.swap (0 : Fin 4) 3).trans
          (Equiv.swap (0 : Fin 4) 2)).trans
            (Equiv.swap (0 : Fin 4) 1)
      let ec : Fin 4 ≃ Fin 4 := p.symm
      refine ⟨er, ec, ?_⟩
      have her0 : er.symm 0 = (1 : Fin 3) := by simp [er]
      have her1 : er.symm 1 = (0 : Fin 3) := by simp [er]
      have hec0 : ec.symm 0 = (3 : Fin 4) := by decide
      have hec1 : ec.symm 1 = (0 : Fin 4) := by decide
      have hec2 : ec.symm 2 = (1 : Fin 4) := by decide
      intro e he
      simp [descentColPathSupport] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [supportRelabel, her0, hec0] using heT
      · simp [supportRelabel, her0, hec1, h10]
      · simp [supportRelabel, her1, hec1, h00]
      · simp [supportRelabel, her1, hec2, h01]
    · refine Or.inr <| Or.inl ?_
      let er : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) 1
      refine ⟨er, Equiv.refl (Fin 4), ?_⟩
      have her0 : er.symm 0 = (1 : Fin 3) := by simp [er]
      have her1 : er.symm 1 = (0 : Fin 3) := by simp [er]
      have her2 : er.symm 2 = (2 : Fin 3) := by decide
      intro e he
      simp [descentRowPathSupport] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp [supportRelabel, her0, h10]
      · simp [supportRelabel, her1, h00]
      · simp [supportRelabel, her1, h01]
      · simpa [supportRelabel, her2] using heT

/-- Finite classification of non-star supports into the local descent shapes. -/
theorem nonstar_support_has_descent_shape :
    ∀ S : Finset MatrixEdge,
      ¬ IsSupportStarForest S →
        (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
          descentCycleSupport ⊆ supportRelabel er ec S) ∨
        (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
          descentRowPathSupport ⊆ supportRelabel er ec S) ∨
        (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
          descentColPathSupport ⊆ supportRelabel er ec S) ∨
        (∃ er : Fin 3 ≃ Fin 3, ∃ ec : Fin 4 ≃ Fin 4,
          descentDoubleStarCore ⊆ supportRelabel er ec S ∧
            supportRelabel er ec S ⊆ descentDoubleStarSupport) := by
  intro S hnotstar
  rcases nonstar_support_has_relabelled_doubleStarCore hnotstar with
    ⟨er, ec, hcore⟩
  rcases descent_shape_or_doubleStar_envelope_of_core hcore with
    hcycle | hrow | hcol | hdouble
  · rcases hcycle with ⟨er₂, ec₂, hcycle⟩
    refine Or.inl ⟨er.trans er₂, ec.trans ec₂, ?_⟩
    rw [← supportRelabel_supportRelabel er er₂ ec ec₂ S]
    exact hcycle
  · rcases hrow with ⟨er₂, ec₂, hrow⟩
    refine Or.inr <| Or.inl ⟨er.trans er₂, ec.trans ec₂, ?_⟩
    rw [← supportRelabel_supportRelabel er er₂ ec ec₂ S]
    exact hrow
  · rcases hcol with ⟨er₂, ec₂, hcol⟩
    refine Or.inr <| Or.inr <| Or.inl ⟨er.trans er₂, ec.trans ec₂, ?_⟩
    rw [← supportRelabel_supportRelabel er er₂ ec ec₂ S]
    exact hcol
  · exact Or.inr <| Or.inr <| Or.inr ⟨er, ec, hcore, hdouble⟩

/-- Positive endpoint of the canonical four-cycle move, as a natural matrix. -/
def cycleMoveNatPlus (U : NatMatrix) (N : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + N else
    if i = 0 ∧ j = 1 then U i j - N else
    if i = 1 ∧ j = 1 then U i j + N else
    if i = 1 ∧ j = 0 then U i j - N else
    U i j

/-- Negative endpoint of the canonical four-cycle move, as a natural matrix. -/
def cycleMoveNatMinus (U : NatMatrix) (P : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j - P else
    if i = 0 ∧ j = 1 then U i j + P else
    if i = 1 ∧ j = 1 then U i j - P else
    if i = 1 ∧ j = 0 then U i j + P else
    U i j

theorem matrixTotalNat_cycleMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h01 : N <= U 0 1) (h10 : N <= U 1 0) :
    matrixTotalNat (cycleMoveNatPlus U N) = matrixTotalNat U := by
  simp [matrixTotalNat, cycleMoveNatPlus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixTotalNat_cycleMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixTotalNat (cycleMoveNatMinus U P) = matrixTotalNat U := by
  simp [matrixTotalNat, cycleMoveNatMinus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixOfNat_cycleMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h01 : N <= U 0 1) (h10 : N <= U 1 0) :
    matrixOfNat (cycleMoveNatPlus U N) =
      cycleMove (matrixOfNat U) (N : Rat) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, cycleMoveNatPlus, cycleMove, h01, h10, Nat.cast_sub]

theorem matrixOfNat_cycleMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixOfNat (cycleMoveNatMinus U P) =
      cycleMove (matrixOfNat U) (-(P : Rat)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, cycleMoveNatMinus, cycleMove, h00, h11, Nat.cast_sub] <;>
      ring

theorem supportCardNat_lt_of_support_ssubset
    {V U : NatMatrix} (h : supportOfNat V ⊂ supportOfNat U) :
    supportCardNat V < supportCardNat U := by
  unfold supportCardNat
  exact Finset.card_lt_card h

theorem supportOfNat_cycleMoveNatPlus_subset
    (U : NatMatrix) (N : Nat)
    (hcycle : descentCycleSupport ⊆ supportOfNat U) :
    supportOfNat (cycleMoveNatPlus U N) ⊆ supportOfNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [cycleMoveNatPlus] at he ⊢ <;> omega

theorem supportOfNat_cycleMoveNatMinus_subset
    (U : NatMatrix) (P : Nat)
    (hcycle : descentCycleSupport ⊆ supportOfNat U) :
    supportOfNat (cycleMoveNatMinus U P) ⊆ supportOfNat U := by
  have h01pos : 0 < U 0 1 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (1 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  have h10pos : 0 < U 1 0 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (0 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [cycleMoveNatMinus] at he ⊢ <;> omega

theorem supportCardNat_cycleMoveNatPlus_lt
    (U : NatMatrix) (N : Nat)
    (hcycle : descentCycleSupport ⊆ supportOfNat U)
    (hNpos : 0 < N) (h01 : N <= U 0 1) (h10 : N <= U 1 0)
    (hNmin : N = Nat.min (U 0 1) (U 1 0)) :
    supportCardNat (cycleMoveNatPlus U N) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_cycleMoveNatPlus_subset U N hcycle, ?_⟩
  intro hsubset
  have h01mem : ((0 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hcycle (by simp [descentCycleSupport])
  have h10mem : ((1 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hcycle (by simp [descentCycleSupport])
  by_cases hle : U 0 1 <= U 1 0
  · have hN : N = U 0 1 := by simpa [hNmin, hle] using hNmin
    have hkilled : ((0 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (cycleMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [cycleMoveNatPlus, hN]
    exact hkilled (hsubset h01mem)
  · have hlt : U 1 0 < U 0 1 := Nat.lt_of_not_ge hle
    have hN : N = U 1 0 := by
      simpa [hNmin, Nat.min_eq_right (le_of_lt hlt)] using hNmin
    have hkilled : ((1 : Fin 3), (0 : Fin 4)) ∉
        supportOfNat (cycleMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [cycleMoveNatPlus, hN]
    exact hkilled (hsubset h10mem)

theorem supportCardNat_cycleMoveNatMinus_lt
    (U : NatMatrix) (P : Nat)
    (hcycle : descentCycleSupport ⊆ supportOfNat U)
    (hPpos : 0 < P) (h00 : P <= U 0 0) (h11 : P <= U 1 1)
    (hPmin : P = Nat.min (U 0 0) (U 1 1)) :
    supportCardNat (cycleMoveNatMinus U P) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_cycleMoveNatMinus_subset U P hcycle, ?_⟩
  intro hsubset
  have h00mem : ((0 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hcycle (by simp [descentCycleSupport])
  have h11mem : ((1 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hcycle (by simp [descentCycleSupport])
  by_cases hle : U 0 0 <= U 1 1
  · have hP : P = U 0 0 := by simpa [hPmin, hle] using hPmin
    have hkilled : ((0 : Fin 3), (0 : Fin 4)) ∉
        supportOfNat (cycleMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [cycleMoveNatMinus, hP]
    exact hkilled (hsubset h00mem)
  · have hlt : U 1 1 < U 0 0 := Nat.lt_of_not_ge hle
    have hP : P = U 1 1 := by
      simpa [hPmin, Nat.min_eq_right (le_of_lt hlt)] using hPmin
    have hkilled : ((1 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (cycleMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [cycleMoveNatMinus, hP]
    exact hkilled (hsubset h11mem)

/-- A support containing the canonical four-cycle has a one-step descent. -/
theorem canonical_cycle_descent
    (U : NatMatrix)
    (hcycle : descentCycleSupport ⊆ supportOfNat U) :
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V <= matrixFNat U ∧
      supportCardNat V < supportCardNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  have h01pos : 0 < U 0 1 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (1 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  have h10pos : 0 < U 1 0 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (0 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hcycle (by simp [descentCycleSupport])
  let P : Nat := Nat.min (U 0 0) (U 1 1)
  let N : Nat := Nat.min (U 0 1) (U 1 0)
  have hPpos : 0 < P := by
    dsimp [P]
    exact lt_min h00pos h11pos
  have hNpos : 0 < N := by
    dsimp [N]
    exact lt_min h01pos h10pos
  have hP00 : P <= U 0 0 := by
    dsimp [P]
    exact Nat.min_le_left _ _
  have hP11 : P <= U 1 1 := by
    dsimp [P]
    exact Nat.min_le_right _ _
  have hN01 : N <= U 0 1 := by
    dsimp [N]
    exact Nat.min_le_left _ _
  have hN10 : N <= U 1 0 := by
    dsimp [N]
    exact Nat.min_le_right _ _
  have hend := matrixF_cycleMove_endpoint_nonincreasing
    (matrixOfNat U) (P := (P : Rat)) (N := (N : Rat))
    (by positivity) (by positivity)
  rcases hend with hplus | hminus
  · refine ⟨cycleMoveNatPlus U N, ?_, ?_, ?_⟩
    · exact matrixTotalNat_cycleMoveNatPlus U N hN01 hN10
    · unfold matrixFNat
      rw [matrixOfNat_cycleMoveNatPlus U N hN01 hN10]
      exact hplus
    · exact supportCardNat_cycleMoveNatPlus_lt U N hcycle hNpos hN01 hN10 rfl
  · refine ⟨cycleMoveNatMinus U P, ?_, ?_, ?_⟩
    · exact matrixTotalNat_cycleMoveNatMinus U P hP00 hP11
    · unfold matrixFNat
      rw [matrixOfNat_cycleMoveNatMinus U P hP00 hP11]
      exact hminus
    · exact supportCardNat_cycleMoveNatMinus_lt U P hcycle hPpos hP00 hP11 rfl

/-- Positive endpoint of the canonical row-oriented path move. -/
def rowPathMoveNatPlus (U : NatMatrix) (N : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + N else
    if i = 1 ∧ j = 0 then U i j - N else
    if i = 1 ∧ j = 1 then U i j + N else
    if i = 2 ∧ j = 1 then U i j - N else
    U i j

/-- Negative endpoint of the canonical row-oriented path move. -/
def rowPathMoveNatMinus (U : NatMatrix) (P : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j - P else
    if i = 1 ∧ j = 0 then U i j + P else
    if i = 1 ∧ j = 1 then U i j - P else
    if i = 2 ∧ j = 1 then U i j + P else
    U i j

theorem matrixTotalNat_rowPathMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h10 : N <= U 1 0) (h21 : N <= U 2 1) :
    matrixTotalNat (rowPathMoveNatPlus U N) = matrixTotalNat U := by
  simp [matrixTotalNat, rowPathMoveNatPlus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixTotalNat_rowPathMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixTotalNat (rowPathMoveNatMinus U P) = matrixTotalNat U := by
  simp [matrixTotalNat, rowPathMoveNatMinus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixOfNat_rowPathMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h10 : N <= U 1 0) (h21 : N <= U 2 1) :
    matrixOfNat (rowPathMoveNatPlus U N) =
      pathMove (matrixOfNat U) (N : Rat) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, rowPathMoveNatPlus, pathMove, h10, h21, Nat.cast_sub]

theorem matrixOfNat_rowPathMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixOfNat (rowPathMoveNatMinus U P) =
      pathMove (matrixOfNat U) (-(P : Rat)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, rowPathMoveNatMinus, pathMove, h00, h11, Nat.cast_sub] <;>
      ring

theorem supportOfNat_rowPathMoveNatPlus_subset
    (U : NatMatrix) (N : Nat)
    (hpath : descentRowPathSupport ⊆ supportOfNat U) :
    supportOfNat (rowPathMoveNatPlus U N) ⊆ supportOfNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [rowPathMoveNatPlus] at he ⊢ <;> omega

theorem supportOfNat_rowPathMoveNatMinus_subset
    (U : NatMatrix) (P : Nat)
    (hpath : descentRowPathSupport ⊆ supportOfNat U) :
    supportOfNat (rowPathMoveNatMinus U P) ⊆ supportOfNat U := by
  have h10pos : 0 < U 1 0 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  have h21pos : 0 < U 2 1 := by
    rw [← mem_supportOfNat_iff U ((2 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [rowPathMoveNatMinus] at he ⊢ <;> omega

theorem supportCardNat_rowPathMoveNatPlus_lt
    (U : NatMatrix) (N : Nat)
    (hpath : descentRowPathSupport ⊆ supportOfNat U)
    (_hNpos : 0 < N) (_h10 : N <= U 1 0) (_h21 : N <= U 2 1)
    (hNmin : N = Nat.min (U 1 0) (U 2 1)) :
    supportCardNat (rowPathMoveNatPlus U N) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_rowPathMoveNatPlus_subset U N hpath, ?_⟩
  intro hsubset
  have h10mem : ((1 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentRowPathSupport])
  have h21mem : ((2 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentRowPathSupport])
  by_cases hle : U 1 0 <= U 2 1
  · have hN : N = U 1 0 := by simpa [hNmin, hle] using hNmin
    have hkilled : ((1 : Fin 3), (0 : Fin 4)) ∉
        supportOfNat (rowPathMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [rowPathMoveNatPlus, hN]
    exact hkilled (hsubset h10mem)
  · have hlt : U 2 1 < U 1 0 := Nat.lt_of_not_ge hle
    have hN : N = U 2 1 := by
      simpa [hNmin, Nat.min_eq_right (le_of_lt hlt)] using hNmin
    have hkilled : ((2 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (rowPathMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [rowPathMoveNatPlus, hN]
    exact hkilled (hsubset h21mem)

theorem supportCardNat_rowPathMoveNatMinus_lt
    (U : NatMatrix) (P : Nat)
    (hpath : descentRowPathSupport ⊆ supportOfNat U)
    (_hPpos : 0 < P) (_h00 : P <= U 0 0) (_h11 : P <= U 1 1)
    (hPmin : P = Nat.min (U 0 0) (U 1 1)) :
    supportCardNat (rowPathMoveNatMinus U P) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_rowPathMoveNatMinus_subset U P hpath, ?_⟩
  intro hsubset
  have h00mem : ((0 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentRowPathSupport])
  have h11mem : ((1 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentRowPathSupport])
  by_cases hle : U 0 0 <= U 1 1
  · have hP : P = U 0 0 := by simpa [hPmin, hle] using hPmin
    have hkilled : ((0 : Fin 3), (0 : Fin 4)) ∉
        supportOfNat (rowPathMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [rowPathMoveNatMinus, hP]
    exact hkilled (hsubset h00mem)
  · have hlt : U 1 1 < U 0 0 := Nat.lt_of_not_ge hle
    have hP : P = U 1 1 := by
      simpa [hPmin, Nat.min_eq_right (le_of_lt hlt)] using hPmin
    have hkilled : ((1 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (rowPathMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [rowPathMoveNatMinus, hP]
    exact hkilled (hsubset h11mem)

/-- A support containing the canonical row-oriented four-edge path descends. -/
theorem canonical_row_path_descent
    (U : NatMatrix)
    (hpath : descentRowPathSupport ⊆ supportOfNat U) :
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V <= matrixFNat U ∧
      supportCardNat V < supportCardNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  have h10pos : 0 < U 1 0 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  have h21pos : 0 < U 2 1 := by
    rw [← mem_supportOfNat_iff U ((2 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentRowPathSupport])
  let P : Nat := Nat.min (U 0 0) (U 1 1)
  let N : Nat := Nat.min (U 1 0) (U 2 1)
  have hPpos : 0 < P := by
    dsimp [P]
    exact lt_min h00pos h11pos
  have hNpos : 0 < N := by
    dsimp [N]
    exact lt_min h10pos h21pos
  have hP00 : P <= U 0 0 := by
    dsimp [P]
    exact Nat.min_le_left _ _
  have hP11 : P <= U 1 1 := by
    dsimp [P]
    exact Nat.min_le_right _ _
  have hN10 : N <= U 1 0 := by
    dsimp [N]
    exact Nat.min_le_left _ _
  have hN21 : N <= U 2 1 := by
    dsimp [N]
    exact Nat.min_le_right _ _
  have hend := matrixF_pathMove_endpoint_nonincreasing
    (matrixOfNat U) (P := (P : Rat)) (N := (N : Rat))
    (by positivity) (by positivity)
  rcases hend with hplus | hminus
  · refine ⟨rowPathMoveNatPlus U N, ?_, ?_, ?_⟩
    · exact matrixTotalNat_rowPathMoveNatPlus U N hN10 hN21
    · unfold matrixFNat
      rw [matrixOfNat_rowPathMoveNatPlus U N hN10 hN21]
      exact hplus
    · exact supportCardNat_rowPathMoveNatPlus_lt U N hpath hNpos hN10 hN21 rfl
  · refine ⟨rowPathMoveNatMinus U P, ?_, ?_, ?_⟩
    · exact matrixTotalNat_rowPathMoveNatMinus U P hP00 hP11
    · unfold matrixFNat
      rw [matrixOfNat_rowPathMoveNatMinus U P hP00 hP11]
      exact hminus
    · exact supportCardNat_rowPathMoveNatMinus_lt U P hpath hPpos hP00 hP11 rfl

/-- Canonical column-oriented four-edge path move on the path
`col 0 - row 0 - col 1 - row 1 - col 2`. -/
def colPathMove (U : Fin 3 → Fin 4 → Rat) (eps : Rat) : Fin 3 → Fin 4 → Rat :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + eps else
    if i = 0 ∧ j = 1 then U i j - eps else
    if i = 1 ∧ j = 1 then U i j + eps else
    if i = 1 ∧ j = 2 then U i j - eps else
    U i j

theorem matrixF_colPathMove_sub
    (U : Fin 3 → Fin 4 → Rat) (eps : Rat) :
    matrixF (colPathMove U eps) - matrixF U =
      eps *
        (2 * colSum U 0 - 2 * colSum U 2 -
          U 0 0 + U 0 1 - U 1 1 + U 1 2) := by
  simp [matrixF, rowSum, colSum, colPathMove, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem matrixF_colPathMove_endpoint_nonincreasing
    (U : Fin 3 → Fin 4 → Rat) {P N : Rat}
    (hP : 0 <= P) (hN : 0 <= N) :
    matrixF (colPathMove U N) <= matrixF U ∨
      matrixF (colPathMove U (-P)) <= matrixF U := by
  let b :=
    2 * colSum U 0 - 2 * colSum U 2 -
      U 0 0 + U 0 1 - U 1 1 + U 1 2
  have hend := endpoint_quadratic_nonpos
    (a := (0 : Rat)) (b := b) (by norm_num) hP hN
  rcases hend with hend | hend
  · left
    rw [← sub_nonpos, matrixF_colPathMove_sub]
    nlinarith
  · right
    rw [← sub_nonpos, matrixF_colPathMove_sub]
    nlinarith

/-- Positive endpoint of the canonical column-oriented path move. -/
def colPathMoveNatPlus (U : NatMatrix) (N : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j + N else
    if i = 0 ∧ j = 1 then U i j - N else
    if i = 1 ∧ j = 1 then U i j + N else
    if i = 1 ∧ j = 2 then U i j - N else
    U i j

/-- Negative endpoint of the canonical column-oriented path move. -/
def colPathMoveNatMinus (U : NatMatrix) (P : Nat) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 0 then U i j - P else
    if i = 0 ∧ j = 1 then U i j + P else
    if i = 1 ∧ j = 1 then U i j - P else
    if i = 1 ∧ j = 2 then U i j + P else
    U i j

theorem matrixTotalNat_colPathMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h01 : N <= U 0 1) (h12 : N <= U 1 2) :
    matrixTotalNat (colPathMoveNatPlus U N) = matrixTotalNat U := by
  simp [matrixTotalNat, colPathMoveNatPlus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixTotalNat_colPathMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixTotalNat (colPathMoveNatMinus U P) = matrixTotalNat U := by
  simp [matrixTotalNat, colPathMoveNatMinus, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixOfNat_colPathMoveNatPlus
    (U : NatMatrix) (N : Nat)
    (h01 : N <= U 0 1) (h12 : N <= U 1 2) :
    matrixOfNat (colPathMoveNatPlus U N) =
      colPathMove (matrixOfNat U) (N : Rat) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, colPathMoveNatPlus, colPathMove, h01, h12, Nat.cast_sub]

theorem matrixOfNat_colPathMoveNatMinus
    (U : NatMatrix) (P : Nat)
    (h00 : P <= U 0 0) (h11 : P <= U 1 1) :
    matrixOfNat (colPathMoveNatMinus U P) =
      colPathMove (matrixOfNat U) (-(P : Rat)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixOfNat, colPathMoveNatMinus, colPathMove, h00, h11, Nat.cast_sub] <;>
      ring

theorem supportOfNat_colPathMoveNatPlus_subset
    (U : NatMatrix) (N : Nat)
    (hpath : descentColPathSupport ⊆ supportOfNat U) :
    supportOfNat (colPathMoveNatPlus U N) ⊆ supportOfNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [colPathMoveNatPlus] at he ⊢ <;> omega

theorem supportOfNat_colPathMoveNatMinus_subset
    (U : NatMatrix) (P : Nat)
    (hpath : descentColPathSupport ⊆ supportOfNat U) :
    supportOfNat (colPathMoveNatMinus U P) ⊆ supportOfNat U := by
  have h01pos : 0 < U 0 1 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  have h12pos : 0 < U 1 2 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (2 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [colPathMoveNatMinus] at he ⊢ <;> omega

theorem supportCardNat_colPathMoveNatPlus_lt
    (U : NatMatrix) (N : Nat)
    (hpath : descentColPathSupport ⊆ supportOfNat U)
    (_hNpos : 0 < N) (_h01 : N <= U 0 1) (_h12 : N <= U 1 2)
    (hNmin : N = Nat.min (U 0 1) (U 1 2)) :
    supportCardNat (colPathMoveNatPlus U N) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_colPathMoveNatPlus_subset U N hpath, ?_⟩
  intro hsubset
  have h01mem : ((0 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentColPathSupport])
  have h12mem : ((1 : Fin 3), (2 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentColPathSupport])
  by_cases hle : U 0 1 <= U 1 2
  · have hN : N = U 0 1 := by simpa [hNmin, hle] using hNmin
    have hkilled : ((0 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (colPathMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [colPathMoveNatPlus, hN]
    exact hkilled (hsubset h01mem)
  · have hlt : U 1 2 < U 0 1 := Nat.lt_of_not_ge hle
    have hN : N = U 1 2 := by
      simpa [hNmin, Nat.min_eq_right (le_of_lt hlt)] using hNmin
    have hkilled : ((1 : Fin 3), (2 : Fin 4)) ∉
        supportOfNat (colPathMoveNatPlus U N) := by
      rw [mem_supportOfNat_iff]
      simp [colPathMoveNatPlus, hN]
    exact hkilled (hsubset h12mem)

theorem supportCardNat_colPathMoveNatMinus_lt
    (U : NatMatrix) (P : Nat)
    (hpath : descentColPathSupport ⊆ supportOfNat U)
    (_hPpos : 0 < P) (_h00 : P <= U 0 0) (_h11 : P <= U 1 1)
    (hPmin : P = Nat.min (U 0 0) (U 1 1)) :
    supportCardNat (colPathMoveNatMinus U P) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_colPathMoveNatMinus_subset U P hpath, ?_⟩
  intro hsubset
  have h00mem : ((0 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentColPathSupport])
  have h11mem : ((1 : Fin 3), (1 : Fin 4)) ∈ supportOfNat U :=
    hpath (by simp [descentColPathSupport])
  by_cases hle : U 0 0 <= U 1 1
  · have hP : P = U 0 0 := by simpa [hPmin, hle] using hPmin
    have hkilled : ((0 : Fin 3), (0 : Fin 4)) ∉
        supportOfNat (colPathMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [colPathMoveNatMinus, hP]
    exact hkilled (hsubset h00mem)
  · have hlt : U 1 1 < U 0 0 := Nat.lt_of_not_ge hle
    have hP : P = U 1 1 := by
      simpa [hPmin, Nat.min_eq_right (le_of_lt hlt)] using hPmin
    have hkilled : ((1 : Fin 3), (1 : Fin 4)) ∉
        supportOfNat (colPathMoveNatMinus U P) := by
      rw [mem_supportOfNat_iff]
      simp [colPathMoveNatMinus, hP]
    exact hkilled (hsubset h11mem)

/-- A support containing the canonical column-oriented four-edge path descends. -/
theorem canonical_col_path_descent
    (U : NatMatrix)
    (hpath : descentColPathSupport ⊆ supportOfNat U) :
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V <= matrixFNat U ∧
      supportCardNat V < supportCardNat U := by
  have h00pos : 0 < U 0 0 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (0 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  have h01pos : 0 < U 0 1 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  have h11pos : 0 < U 1 1 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (1 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  have h12pos : 0 < U 1 2 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (2 : Fin 4))]
    exact hpath (by simp [descentColPathSupport])
  let P : Nat := Nat.min (U 0 0) (U 1 1)
  let N : Nat := Nat.min (U 0 1) (U 1 2)
  have hPpos : 0 < P := by
    dsimp [P]
    exact lt_min h00pos h11pos
  have hNpos : 0 < N := by
    dsimp [N]
    exact lt_min h01pos h12pos
  have hP00 : P <= U 0 0 := by
    dsimp [P]
    exact Nat.min_le_left _ _
  have hP11 : P <= U 1 1 := by
    dsimp [P]
    exact Nat.min_le_right _ _
  have hN01 : N <= U 0 1 := by
    dsimp [N]
    exact Nat.min_le_left _ _
  have hN12 : N <= U 1 2 := by
    dsimp [N]
    exact Nat.min_le_right _ _
  have hend := matrixF_colPathMove_endpoint_nonincreasing
    (matrixOfNat U) (P := (P : Rat)) (N := (N : Rat))
    (by positivity) (by positivity)
  rcases hend with hplus | hminus
  · refine ⟨colPathMoveNatPlus U N, ?_, ?_, ?_⟩
    · exact matrixTotalNat_colPathMoveNatPlus U N hN01 hN12
    · unfold matrixFNat
      rw [matrixOfNat_colPathMoveNatPlus U N hN01 hN12]
      exact hplus
    · exact supportCardNat_colPathMoveNatPlus_lt U N hpath hNpos hN01 hN12 rfl
  · refine ⟨colPathMoveNatMinus U P, ?_, ?_, ?_⟩
    · exact matrixTotalNat_colPathMoveNatMinus U P hP00 hP11
    · unfold matrixFNat
      rw [matrixOfNat_colPathMoveNatMinus U P hP00 hP11]
      exact hminus
    · exact supportCardNat_colPathMoveNatMinus_lt U P hpath hPpos hP00 hP11 rfl

theorem entry_eq_zero_of_support_subset
    (U : NatMatrix) {S : Finset MatrixEdge}
    (hsub : supportOfNat U ⊆ S) {i : Fin 3} {j : Fin 4}
    (h : (i, j) ∉ S) :
    U i j = 0 := by
  exact entry_eq_zero_of_not_mem_support U (fun hmem => h (hsub hmem))

/-- Delete the canonical double-star central edge and move its mass to the
row-side leaf. -/
def doubleStarMoveXNat (U : NatMatrix) : NatMatrix :=
  fun i j =>
    if i = 0 ∧ j = 1 then U i j + U 0 0 else
    if i = 0 ∧ j = 0 then 0 else
    U i j

/-- Delete the canonical double-star central edge and move its mass to the
column-side leaf. -/
def doubleStarMoveZNat (U : NatMatrix) : NatMatrix :=
  fun i j =>
    if i = 1 ∧ j = 0 then U i j + U 0 0 else
    if i = 0 ∧ j = 0 then 0 else
    U i j

theorem matrixTotalNat_doubleStarMoveXNat (U : NatMatrix) :
    matrixTotalNat (doubleStarMoveXNat U) = matrixTotalNat U := by
  simp [matrixTotalNat, doubleStarMoveXNat, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem matrixTotalNat_doubleStarMoveZNat (U : NatMatrix) :
    matrixTotalNat (doubleStarMoveZNat U) = matrixTotalNat U := by
  simp [matrixTotalNat, doubleStarMoveZNat, Fin.sum_univ_three, Fin.sum_univ_four]
  omega

theorem supportOfNat_doubleStarMoveXNat_subset
    (U : NatMatrix)
    (hcore : descentDoubleStarCore ⊆ supportOfNat U) :
    supportOfNat (doubleStarMoveXNat U) ⊆ supportOfNat U := by
  have h01pos : 0 < U 0 1 := by
    rw [← mem_supportOfNat_iff U ((0 : Fin 3), (1 : Fin 4))]
    exact hcore (by simp [descentDoubleStarCore])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [doubleStarMoveXNat] at he ⊢ <;> omega

theorem supportOfNat_doubleStarMoveZNat_subset
    (U : NatMatrix)
    (hcore : descentDoubleStarCore ⊆ supportOfNat U) :
    supportOfNat (doubleStarMoveZNat U) ⊆ supportOfNat U := by
  have h10pos : 0 < U 1 0 := by
    rw [← mem_supportOfNat_iff U ((1 : Fin 3), (0 : Fin 4))]
    exact hcore (by simp [descentDoubleStarCore])
  intro e he
  rw [mem_supportOfNat_iff] at he ⊢
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [doubleStarMoveZNat] at he ⊢ <;> omega

theorem supportCardNat_doubleStarMoveXNat_lt
    (U : NatMatrix)
    (hcore : descentDoubleStarCore ⊆ supportOfNat U) :
    supportCardNat (doubleStarMoveXNat U) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_doubleStarMoveXNat_subset U hcore, ?_⟩
  intro hsubset
  have h00mem : ((0 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hcore (by simp [descentDoubleStarCore])
  have hkilled : ((0 : Fin 3), (0 : Fin 4)) ∉
      supportOfNat (doubleStarMoveXNat U) := by
    rw [mem_supportOfNat_iff]
    simp [doubleStarMoveXNat]
  exact hkilled (hsubset h00mem)

theorem supportCardNat_doubleStarMoveZNat_lt
    (U : NatMatrix)
    (hcore : descentDoubleStarCore ⊆ supportOfNat U) :
    supportCardNat (doubleStarMoveZNat U) < supportCardNat U := by
  apply supportCardNat_lt_of_support_ssubset
  refine ⟨supportOfNat_doubleStarMoveZNat_subset U hcore, ?_⟩
  intro hsubset
  have h00mem : ((0 : Fin 3), (0 : Fin 4)) ∈ supportOfNat U :=
    hcore (by simp [descentDoubleStarCore])
  have hkilled : ((0 : Fin 3), (0 : Fin 4)) ∉
      supportOfNat (doubleStarMoveZNat U) := by
    rw [mem_supportOfNat_iff]
    simp [doubleStarMoveZNat]
  exact hkilled (hsubset h00mem)

theorem matrixFNat_doubleStarMoveX_sub
    (U : NatMatrix)
    (h11 : U 1 1 = 0) (h12 : U 1 2 = 0)
    (h13 : U 1 3 = 0) (h21 : U 2 1 = 0) :
    matrixFNat U - matrixFNat (doubleStarMoveXNat U) =
      (U 0 0 : Rat) * (2 * (U 2 0 : Rat) + 2 * (U 1 0 : Rat) - (U 0 1 : Rat)) := by
  simp [matrixFNat, matrixOfNat, matrixF, rowSum, colSum, doubleStarMoveXNat,
    Fin.sum_univ_three, Fin.sum_univ_four, h11, h12, h13, h21]
  ring

theorem matrixFNat_doubleStarMoveZ_sub
    (U : NatMatrix)
    (h11 : U 1 1 = 0) (h12 : U 1 2 = 0)
    (h13 : U 1 3 = 0) (h21 : U 2 1 = 0) :
    matrixFNat U - matrixFNat (doubleStarMoveZNat U) =
      (U 0 0 : Rat) *
        (2 * ((U 0 2 : Rat) + (U 0 3 : Rat)) + 2 * (U 0 1 : Rat) - (U 1 0 : Rat)) := by
  simp [matrixFNat, matrixOfNat, matrixF, rowSum, colSum, doubleStarMoveZNat,
    Fin.sum_univ_three, Fin.sum_univ_four, h11, h12, h13, h21]
  ring

/-- A support in the canonical double-star envelope has a one-step descent. -/
theorem canonical_doubleStar_descent
    (U : NatMatrix)
    (hcore : descentDoubleStarCore ⊆ supportOfNat U)
    (henv : supportOfNat U ⊆ descentDoubleStarSupport) :
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V <= matrixFNat U ∧
      supportCardNat V < supportCardNat U := by
  have h11 : U 1 1 = 0 := entry_eq_zero_of_support_subset U henv
    (by simp [descentDoubleStarSupport])
  have h12 : U 1 2 = 0 := entry_eq_zero_of_support_subset U henv
    (by simp [descentDoubleStarSupport])
  have h13 : U 1 3 = 0 := entry_eq_zero_of_support_subset U henv
    (by simp [descentDoubleStarSupport])
  have h21 : U 2 1 = 0 := entry_eq_zero_of_support_subset U henv
    (by simp [descentDoubleStarSupport])
  have hx0 : 0 <= (U 0 1 : Rat) := by positivity
  have hy0 : 0 <= (U 0 0 : Rat) := by positivity
  have hz0 : 0 <= (U 1 0 : Rat) := by positivity
  have hA : 0 <= (U 0 2 : Rat) + (U 0 3 : Rat) := by positivity
  have hB : 0 <= (U 2 0 : Rat) := by positivity
  rcases doubleStar_coeff_nonneg
      (A := (U 0 2 : Rat) + (U 0 3 : Rat))
      (B := (U 2 0 : Rat))
      (x := (U 0 1 : Rat))
      (z := (U 1 0 : Rat)) hA hB hx0 hz0 with hcoef | hcoef
  · refine ⟨doubleStarMoveXNat U, matrixTotalNat_doubleStarMoveXNat U, ?_, ?_⟩
    · rw [← sub_nonneg, matrixFNat_doubleStarMoveX_sub U h11 h12 h13 h21]
      exact mul_nonneg hy0 hcoef
    · exact supportCardNat_doubleStarMoveXNat_lt U hcore
  · refine ⟨doubleStarMoveZNat U, matrixTotalNat_doubleStarMoveZNat U, ?_, ?_⟩
    · rw [← sub_nonneg, matrixFNat_doubleStarMoveZ_sub U h11 h12 h13 h21]
      exact mul_nonneg hy0 hcoef
    · exact supportCardNat_doubleStarMoveZNat_lt U hcore

theorem descent_of_relabel_symm
    (er : Fin 3 ≃ Fin 3) (ec : Fin 4 ≃ Fin 4)
    (U : NatMatrix)
    (h :
      ∃ W : NatMatrix,
        matrixTotalNat W = matrixTotalNat (relabelNatMatrix er.symm ec.symm U) ∧
        matrixFNat W <= matrixFNat (relabelNatMatrix er.symm ec.symm U) ∧
        supportCardNat W < supportCardNat (relabelNatMatrix er.symm ec.symm U)) :
    ∃ V : NatMatrix,
      matrixTotalNat V = matrixTotalNat U ∧
      matrixFNat V <= matrixFNat U ∧
      supportCardNat V < supportCardNat U := by
  rcases h with ⟨W, htotal, hF, hcard⟩
  refine ⟨relabelNatMatrix er ec W, ?_, ?_, ?_⟩
  · rw [matrixTotalNat_relabelNatMatrix, htotal, matrixTotalNat_relabelNatMatrix]
  · rw [matrixFNat_relabelNatMatrix]
    rw [matrixFNat_relabelNatMatrix] at hF
    exact hF
  · rw [supportCardNat_relabelNatMatrix]
    rw [supportCardNat_relabelNatMatrix] at hcard
    exact hcard

/-- The one-step support descent lemma from Section 7. -/
theorem support_descent_step_proven : SupportDescentStepStatement := by
  intro U hnotstar
  rcases nonstar_support_has_descent_shape (supportOfNat U) hnotstar with
    hcycle | hrow | hcol | hdouble
  · rcases hcycle with ⟨er, ec, hcycle⟩
    apply descent_of_relabel_symm er ec U
    apply canonical_cycle_descent
    rw [supportOfNat_relabelNatMatrix]
    simpa using hcycle
  · rcases hrow with ⟨er, ec, hrow⟩
    apply descent_of_relabel_symm er ec U
    apply canonical_row_path_descent
    rw [supportOfNat_relabelNatMatrix]
    simpa using hrow
  · rcases hcol with ⟨er, ec, hcol⟩
    apply descent_of_relabel_symm er ec U
    apply canonical_col_path_descent
    rw [supportOfNat_relabelNatMatrix]
    simpa using hcol
  · rcases hdouble with ⟨er, ec, hcore, henv⟩
    apply descent_of_relabel_symm er ec U
    apply canonical_doubleStar_descent
    · rw [supportOfNat_relabelNatMatrix]
      simpa using hcore
    · rw [supportOfNat_relabelNatMatrix]
      simpa using henv

end Lollipop

/-!
Manuscript Lemma 7.2 (`lem:compression`): support compression preserves total
mass, does not increase `F`, and terminates at a star forest.
-/

namespace Lollipop.Manuscript.Lemma_7_2

abbrev CoreStatement : Prop := SupportCompressionStatement

end Lollipop.Manuscript.Lemma_7_2

namespace Lollipop.Manuscript.Lemma_7_2

theorem proof : CoreStatement := by
  exact support_compression_of_descent_step support_descent_step_proven

end Lollipop.Manuscript.Lemma_7_2

/-!
## Partitions with prescribed class sizes

For a quadruple `q` of total `n`, `canonicalQuadCluster q` partitions `Fin n`
into four classes of sizes `q 0, …, q 3`.  It is used by the sharpness
construction of Theorem 4.1 and by the four-cluster blow-up of Lemma 8.4.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

open BigOperators

/-- Fiber of a cluster map over one Karlsson base cluster. -/
def clusterFiber {n : Nat} (cluster : Fin n → Fin 4) (r : Fin 4) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => cluster i = r)

/-- The finite type containing one element for each intended lollipop in each
of the four clusters of a quadruple. -/
abbrev quadClusterIndex {n : Nat} (q : QuadVec n) : Type :=
  Σ r : Fin 4, Fin ((q r : Nat))

theorem quadClusterIndex_card {n : Nat} {q : QuadVec n}
    (hq : q ∈ quadVecs n) :
    Fintype.card (quadClusterIndex q) = n := by
  rw [quadVecs, Finset.mem_filter] at hq
  have hsum : (∑ r : Fin 4, (q r : Nat)) = n := by
    simpa [quadVecSum] using hq.2
  simp [quadClusterIndex, hsum]

/-- Noncomputably identify `Fin n` with the disjoint union of four finite
cluster fibers having sizes prescribed by `q`. -/
noncomputable def quadClusterEquiv {n : Nat} (q : QuadVec n)
    (hq : q ∈ quadVecs n) :
    Fin n ≃ quadClusterIndex q :=
  (Fintype.equivFinOfCardEq (quadClusterIndex_card (q := q) hq)).symm

/-- Canonical cluster map obtained from the first coordinate of the finite
equivalence with the disjoint union of four fibers. -/
noncomputable def canonicalQuadCluster {n : Nat} (q : QuadVec n)
    (hq : q ∈ quadVecs n) :
    Fin n → Fin 4 :=
  fun i => (quadClusterEquiv q hq i).1

/-- The subtype of the sigma cluster index over one fixed cluster is exactly
that cluster's finite fiber. -/
def quadClusterIndexFiberEquiv {n : Nat} (q : QuadVec n) (r : Fin 4) :
    {x : quadClusterIndex q // x.1 = r} ≃ Fin ((q r : Nat)) where
  toFun x :=
    Fin.cast (by
      exact congrArg (fun s : Fin 4 => (q s : Nat)) x.2) x.1.2
  invFun y := ⟨⟨r, y⟩, rfl⟩
  left_inv := by
    intro x
    rcases x with ⟨⟨s, y⟩, hsr⟩
    subst hsr
    simp
  right_inv := by
    intro y
    simp

theorem canonicalQuadCluster_card_eq
    {n : Nat} (q : QuadVec n) (hq : q ∈ quadVecs n) (r : Fin 4) :
    (((clusterFiber (canonicalQuadCluster q hq) r).card : Nat) : Rat) =
      quadEntry q r := by
  let e := quadClusterEquiv q hq
  let cluster := canonicalQuadCluster q hq
  have hmem :
      ∀ i : Fin n, i ∈ clusterFiber cluster r ↔ cluster i = r := by
    intro i
    simp [clusterFiber]
  let memEquiv :
      {i : Fin n // i ∈ clusterFiber cluster r} ≃
        {i : Fin n // cluster i = r} :=
    Equiv.subtypeEquivRight hmem
  have hsub :
      ∀ i : Fin n, cluster i = r ↔ (e i).1 = r := by
    intro i
    rfl
  let imageEquiv :
      {i : Fin n // cluster i = r} ≃
        {x : quadClusterIndex q // x.1 = r} :=
    e.subtypeEquiv hsub
  let fiberEquiv :
      {i : Fin n // i ∈ clusterFiber cluster r} ≃ Fin ((q r : Nat)) :=
    memEquiv.trans (imageEquiv.trans (quadClusterIndexFiberEquiv q r))
  have hcard :
      (clusterFiber cluster r).card = (q r : Nat) := by
    calc
      (clusterFiber cluster r).card =
          Fintype.card {i : Fin n // i ∈ clusterFiber cluster r} := by
            exact (Fintype.card_coe (clusterFiber cluster r)).symm
      _ = Fintype.card (Fin ((q r : Nat))) := Fintype.card_congr fiberEquiv
      _ = (q r : Nat) := Fintype.card_fin ((q r : Nat))
  rw [hcard]
  rfl

end ExplicitInputs
end TheoremOneManuscript
end Lollipop
