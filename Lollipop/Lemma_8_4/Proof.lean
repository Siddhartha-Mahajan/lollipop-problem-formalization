import Lollipop.Lemma_8_3.Proof
import Lollipop.Lemma_3_4.Proof
import Lollipop.Proposition_2_1.Proof
import Lollipop.Theorem_4_1.Proof
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Finite component bounds for primitive lollipop carrier intersections.

`SphereBridge` proves the geometric uniqueness facts: two circles have at most
two common points, a ray-supporting line and a circle have at most two common
points, and two noncoincident ray-supporting lines have at most one common
ray-ray point.  This file turns those set-level facts into reusable finite
cardinality bounds for carrier-intersection witnesses.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- A finite subset of a circle-circle component has at most two points when
the two lifted circles are distinct. -/
theorem finset_card_le_two_of_forall_mem_euclideanCircleCircleSet
    {L M : EuclideanLollipop}
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius)
    (S : Finset EuclideanR2)
    (hS : ∀ p ∈ S, p ∈ euclideanCircleCircleSet L M) :
    S.card ≤ 2 := by
  by_contra hle
  have hgt : 2 < S.card := Nat.lt_of_not_ge hle
  rcases Finset.two_lt_card.1 hgt with
    ⟨p₁, hp₁S, p₂, hp₂S, p, hpS, hp₁₂, hp₁p, hp₂p⟩
  rcases eq_or_eq_of_mem_euclideanCircleCircleSet_of_two_witnesses
      hLM hp₁₂ (hS p₁ hp₁S) (hS p₂ hp₂S) (hS p hpS) with hp_eq | hp_eq
  · exact hp₁p hp_eq.symm
  · exact hp₂p hp_eq.symm

/-- A finite subset of a circle-ray component has at most two points. -/
theorem finset_card_le_two_of_forall_mem_euclideanCircleRaySet
    {L M : EuclideanLollipop}
    (S : Finset EuclideanR2)
    (hS : ∀ p ∈ S, p ∈ euclideanCircleRaySet L M) :
    S.card ≤ 2 := by
  by_contra hle
  have hgt : 2 < S.card := Nat.lt_of_not_ge hle
  rcases Finset.two_lt_card.1 hgt with
    ⟨p₁, hp₁S, p₂, hp₂S, p, hpS, hp₁₂, hp₁p, hp₂p⟩
  rcases eq_or_eq_of_mem_euclideanCircleRaySet_of_two_witnesses
      hp₁₂ (hS p₁ hp₁S) (hS p₂ hp₂S) (hS p hpS) with hp_eq | hp_eq
  · exact hp₁p hp_eq.symm
  · exact hp₂p hp_eq.symm

/-- A finite subset of a ray-circle component has at most two points. -/
theorem finset_card_le_two_of_forall_mem_euclideanRayCircleSet
    {L M : EuclideanLollipop}
    (S : Finset EuclideanR2)
    (hS : ∀ p ∈ S, p ∈ euclideanRayCircleSet L M) :
    S.card ≤ 2 := by
  by_contra hle
  have hgt : 2 < S.card := Nat.lt_of_not_ge hle
  rcases Finset.two_lt_card.1 hgt with
    ⟨p₁, hp₁S, p₂, hp₂S, p, hpS, hp₁₂, hp₁p, hp₂p⟩
  rcases eq_or_eq_of_mem_euclideanRayCircleSet_of_two_witnesses
      hp₁₂ (hS p₁ hp₁S) (hS p₂ hp₂S) (hS p hpS) with hp_eq | hp_eq
  · exact hp₁p hp_eq.symm
  · exact hp₂p hp_eq.symm

/-- A finite subset of a ray-ray component has at most one point when the
supporting ray lines are distinct. -/
theorem finset_card_le_one_of_forall_mem_euclideanRayRaySet
    {L M : EuclideanLollipop}
    (hline : euclideanRayLine L ≠ euclideanRayLine M)
    (S : Finset EuclideanR2)
    (hS : ∀ p ∈ S, p ∈ euclideanRayRaySet L M) :
    S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p₁ hp₁S p₂ hp₂S
  exact eq_of_mem_euclideanRayRaySet_of_rayLine_ne hline
    (hS p₁ hp₁S) (hS p₂ hp₂S)

/-- Lift a primitive finite crossing witness to the mathlib Euclidean plane. -/
noncomputable def liftedCrossingFinset (S : Finset R2) : Finset EuclideanR2 :=
  S.image toEuclideanR2

@[simp]
theorem liftedCrossingFinset_card (S : Finset R2) :
    (liftedCrossingFinset S).card = S.card := by
  classical
  exact Finset.card_image_of_injective S toEuclideanR2_injective

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
Finite carrier witnesses from the proved component bounds.

The primitive geometry layer proves that every finite subset of the lifted
circle/ray components has the expected cardinality bound.  This file converts
those bounds into actual `Set.Finite` and `Finset` witnesses.  It is kept in the
`CompleteFormalization` folder so it refines the theorem boundary without
changing the older proof stack.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace CompleteFormalization

open PrimitiveGeometry

namespace FiniteCarrier

noncomputable section

/-- If every finite subset of a set has bounded cardinality, then the set is
finite.  Mathlib supplies the contrapositive direction via
`Set.Infinite.exists_subset_card_eq`. -/
theorem finite_of_forall_finset_subset_card_le
    {α : Type*} {s : Set α} {N : Nat}
    (h : ∀ T : Finset α, (T : Set α) ⊆ s → T.card ≤ N) :
    s.Finite := by
  by_contra hfinite
  have hinfinite : s.Infinite := hfinite
  rcases hinfinite.exists_subset_card_eq (N + 1) with ⟨T, hTsub, hTcard⟩
  have hle : T.card ≤ N := h T hTsub
  omega

/-- A lifted circle-circle component is finite when the two lifted circles are
distinct. -/
theorem euclideanCircleCircleSet_finite
    {L M : EuclideanLollipop}
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius) :
    (euclideanCircleCircleSet L M).Finite := by
  refine finite_of_forall_finset_subset_card_le (N := 2) ?_
  intro S hS
  exact finset_card_le_two_of_forall_mem_euclideanCircleCircleSet hLM S
    (by
      intro p hp
      exact hS hp)

/-- A lifted circle-ray component is finite. -/
theorem euclideanCircleRaySet_finite
    (L M : EuclideanLollipop) :
    (euclideanCircleRaySet L M).Finite := by
  refine finite_of_forall_finset_subset_card_le (N := 2) ?_
  intro S hS
  exact finset_card_le_two_of_forall_mem_euclideanCircleRaySet S
    (by
      intro p hp
      exact hS hp)

/-- A lifted ray-circle component is finite. -/
theorem euclideanRayCircleSet_finite
    (L M : EuclideanLollipop) :
    (euclideanRayCircleSet L M).Finite := by
  refine finite_of_forall_finset_subset_card_le (N := 2) ?_
  intro S hS
  exact finset_card_le_two_of_forall_mem_euclideanRayCircleSet S
    (by
      intro p hp
      exact hS hp)

/-- A lifted ray-ray component is finite when the supporting ray lines are
distinct. -/
theorem euclideanRayRaySet_finite
    {L M : EuclideanLollipop}
    (hline : euclideanRayLine L ≠ euclideanRayLine M) :
    (euclideanRayRaySet L M).Finite := by
  refine finite_of_forall_finset_subset_card_le (N := 1) ?_
  intro S hS
  exact finset_card_le_one_of_forall_mem_euclideanRayRaySet hline S
    (by
      intro p hp
      exact hS hp)

/-- The whole lifted carrier intersection is finite under the two generic
noncoincidence hypotheses used throughout the upper-bound proof. -/
theorem euclideanPairIntersectionSet_finite
    {L M : EuclideanLollipop}
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius)
    (hline : euclideanRayLine L ≠ euclideanRayLine M) :
    (euclideanPairIntersectionSet L M).Finite := by
  let U : Set EuclideanR2 :=
    euclideanCircleCircleSet L M ∪ euclideanCircleRaySet L M ∪
      euclideanRayCircleSet L M ∪ euclideanRayRaySet L M
  have hUfinite : U.Finite := by
    dsimp [U]
    exact (((euclideanCircleCircleSet_finite hLM).union
      (euclideanCircleRaySet_finite L M)).union
      (euclideanRayCircleSet_finite L M)).union
      (euclideanRayRaySet_finite hline)
  refine hUfinite.subset ?_
  intro p hp
  rcases mem_euclideanPairIntersectionSet_iff.1 hp with hcc | hcr | hrc | hrr
  · exact Or.inl (Or.inl (Or.inl hcc))
  · exact Or.inl (Or.inl (Or.inr hcr))
  · exact Or.inl (Or.inr hrc)
  · exact Or.inr hrr

/-- The primitive carrier intersection is finite under the generic
noncoincidence hypotheses. -/
theorem pairIntersectionSet_finite
    {L M : EuclideanLollipop}
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius)
    (hline : euclideanRayLine L ≠ euclideanRayLine M) :
    (pairIntersectionSet L M).Finite := by
  have hE : (euclideanPairIntersectionSet L M).Finite :=
    euclideanPairIntersectionSet_finite hLM hline
  have hpre :
      ({p : R2 | toEuclideanR2 p ∈ euclideanPairIntersectionSet L M}).Finite := by
    exact hE.preimage
      (by
        intro x _hx y _hy hxy
        exact toEuclideanR2_injective hxy)
  simpa [pairIntersectionSet_eq_preimage_euclideanPairIntersectionSet] using hpre

/-- The finite primitive carrier-intersection witness produced from the generic
noncoincidence hypotheses. -/
noncomputable def pairIntersectionFinset
    (L M : EuclideanLollipop)
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius)
    (hline : euclideanRayLine L ≠ euclideanRayLine M) : Finset R2 :=
  (pairIntersectionSet_finite hLM hline).toFinset

/-- Local arrangement-indexed finite witness for one unordered pair. -/
noncomputable def arrangementPairIntersectionFinset
    {n : Nat} (A : EuclideanLollipopArrangement n)
    {i j : Fin n} (_hij : i < j)
    (hLM :
      euclideanSphere (A.lollipop i).center (A.lollipop i).radius ≠
        euclideanSphere (A.lollipop j).center (A.lollipop j).radius)
    (hline :
      euclideanRayLine (A.lollipop i) ≠ euclideanRayLine (A.lollipop j)) :
    Finset R2 :=
  pairIntersectionFinset (A.lollipop i) (A.lollipop j) hLM hline

/-- The automatic pairwise crossing table obtained by counting each finite
carrier intersection.  Unordered pairs `i < j` get their exact finite-witness
cardinality; other entries are set to zero because the formal upper pipeline
only consumes increasing pairs. -/
noncomputable def automaticCarrierCrossingTable
    {n : Nat} (A : EuclideanLollipopArrangement n)
    (hLM :
      ∀ i j : Fin n, i < j →
        euclideanSphere (A.lollipop i).center (A.lollipop i).radius ≠
          euclideanSphere (A.lollipop j).center (A.lollipop j).radius)
    (hline :
      ∀ i j : Fin n, i < j →
        euclideanRayLine (A.lollipop i) ≠
          euclideanRayLine (A.lollipop j)) :
    Fin n → Fin n → Rat :=
  fun i j =>
    if hij : i < j then
      ((arrangementPairIntersectionFinset A hij (hLM i j hij)
        (hline i j hij)).card : Rat)
    else
      0

end

end FiniteCarrier
end CompleteFormalization
end TheoremOneManuscript
end Lollipop

/-!
Table-shaped Karlsson lower construction data.

`ExplicitInputs/Lower.lean` asks the lower construction to prove directly
that its crossing count is `lowerCrossingsOfQuad q`.  This file splits that
obligation into the manuscript's four-cluster crossing table: intra-cluster
pairs contribute `4`, the exceptional inter-cluster pair `(0,1)` contributes
`5`, and the other five inter-cluster pairs contribute `7`.  Lean proves that
the finite table sum is exactly the old `lowerCrossingsOfQuad` formula.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

universe u

/-- The inter-cluster part of Karlsson's four-cluster lower crossing table.
This function is intended for ordered pairs `i < j`; on that support the only
exceptional pair is `(0,1)`. -/
def karlssonInterClusterCrossing (i j : Fin 4) : Rat :=
  if (i : Nat) = 0 ∧ (j : Nat) = 1 then 5 else 7

/-- Karlsson's four-cluster crossing count as a finite table sum over the
four cluster sizes. -/
def karlssonClusterTableCrossingsQ (m : Fin 4 → Rat) : Rat :=
  (∑ i : Fin 4, 4 * binomTwoQ (m i)) +
    karlssonInterClusterCrossing 0 1 * m 0 * m 1 +
    karlssonInterClusterCrossing 0 2 * m 0 * m 2 +
    karlssonInterClusterCrossing 0 3 * m 0 * m 3 +
    karlssonInterClusterCrossing 1 2 * m 1 * m 2 +
    karlssonInterClusterCrossing 1 3 * m 1 * m 3 +
    karlssonInterClusterCrossing 2 3 * m 2 * m 3

/-- The finite table-sum form is exactly the lower crossing polynomial used
throughout the theorem stack. -/
theorem karlssonClusterTableCrossingsQ_eq_lowerCrossingsQ
    (m : Fin 4 → Rat) :
    karlssonClusterTableCrossingsQ m =
      lowerCrossingsQ (m 0) (m 1) (m 2) (m 3) := by
  unfold karlssonClusterTableCrossingsQ lowerCrossingsQ
    karlssonInterClusterCrossing binomTwoQ
  norm_num [Fin.sum_univ_four]
  ring

/-- Karlsson's four-cluster table count for a bounded integer quadruple. -/
def karlssonClusterTableCrossingsOfQuad {n : Nat} (q : QuadVec n) : Rat :=
  karlssonClusterTableCrossingsQ (fun i => quadEntry q i)

/-- The table count attached to a quadruple is the existing lower crossing
count attached to that quadruple. -/
theorem karlssonClusterTableCrossingsOfQuad_eq_lowerCrossingsOfQuad
    {n : Nat} (q : QuadVec n) :
    karlssonClusterTableCrossingsOfQuad q = lowerCrossingsOfQuad q := by
  unfold karlssonClusterTableCrossingsOfQuad lowerCrossingsOfQuad
  exact karlssonClusterTableCrossingsQ_eq_lowerCrossingsQ
    (fun i => quadEntry q i)

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Clustered Karlsson lower construction data.

`LowerTable.lean` certifies a lower arrangement by the four cluster sizes
alone.  This file exposes one more layer of the blow-up construction: the
constructed `n` lollipops carry a cluster map into the four Karlsson base
lollipops, individual unordered lollipop pairs are counted by the corresponding
same-cluster/inter-cluster table value, and the individual-pair sum collapses
to the four-cluster table count.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

universe u

/-- Symmetric pair contribution determined by two cluster labels in the
Karlsson blow-up: copies in the same cluster contribute `4`; the two
exceptional clusters `0` and `1` contribute `5`; all other inter-cluster pairs
contribute `7`. -/
def karlssonClusterPairCrossing (a b : Fin 4) : Rat :=
  if a = b then
    4
  else if ((a : Nat) = 0 ∧ (b : Nat) = 1) ∨
      ((a : Nat) = 1 ∧ (b : Nat) = 0) then
    5
  else
    7

/-- Nat-valued version of the same `4/5/7` cluster table.  This is useful for
finite lower witnesses, whose sizes are natural numbers. -/
def karlssonClusterPairCrossingNat (a b : Fin 4) : Nat :=
  if a = b then
    4
  else if ((a : Nat) = 0 ∧ (b : Nat) = 1) ∨
      ((a : Nat) = 1 ∧ (b : Nat) = 0) then
    5
  else
    7

/-- Individual-pair Karlsson table sum for a chosen cluster map on the `n`
lollipops. -/
def clusteredKarlssonPairTableCrossings
    {n : Nat} (cluster : Fin n → Fin 4) : Rat :=
  pairSum n (fun i j => karlssonClusterPairCrossing (cluster i) (cluster j))

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Pair-counted clustered Karlsson lower construction data.

`ClusteredLower.lean` exposes the individual cluster map, but its witness still
contains the collapsed equality from the individual-pair sum to the
four-cluster Karlsson table.  This module splits that equality into finite
pair-count facts.  Lean proves:

* the individual pair sum is the sum over oriented cluster-label pair counts;
* the oriented count table collapses to Karlsson's six unordered inter-cluster
  terms plus the four same-cluster terms;
* the resulting table is the already-checked lower polynomial.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

universe u

open BigOperators

/-- The `pairFinset` pairs whose two endpoints lie in a subset `s` are counted
by `#s choose 2`.  This is the subset version of `pairFinset_card`. -/
theorem pairFinset_filter_mem_card
    {n : Nat} (s : Finset (Fin n)) :
    ((pairFinset n).filter (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ s)).card =
      s.card.choose 2 := by
  classical
  have hfilter :
      (pairFinset n).filter (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ s) =
        s.offDiag.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    ext p
    by_cases hlt : p.1 < p.2
    · simp [pairFinset, Finset.mem_offDiag, hlt, ne_of_lt hlt,
        and_comm]
    · simp [pairFinset, Finset.mem_offDiag, hlt]
  rw [hfilter]
  have hsum :=
    Finset.sum_sym2_filter_not_isDiag (s := s) (p := fun _ => (1 : Nat))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hsumNat :
      (s.sym2.filter fun a : Sym2 (Fin n) => ¬a.IsDiag).card =
        (s.offDiag.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    exact_mod_cast hsum
  rw [← hsumNat, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag]
  exact Sym2.card_image_offDiag s

/-- For two disjoint subsets, the two canonical orientations of inter-set
pairs in `pairFinset` add up to the product of the subset cardinalities. -/
theorem pairFinset_filter_inter_card
    {n : Nat} (s t : Finset (Fin n)) (hst : Disjoint s t) :
    ((pairFinset n).filter
        (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ t)).card +
      ((pairFinset n).filter
        (fun p : Fin n × Fin n => p.1 ∈ t ∧ p.2 ∈ s)).card =
        s.card * t.card := by
  classical
  let stLT : Finset (Fin n × Fin n) :=
    (s ×ˢ t).filter (fun p : Fin n × Fin n => p.1 < p.2)
  let stGT : Finset (Fin n × Fin n) :=
    (s ×ˢ t).filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hfirst :
      stLT =
        (pairFinset n).filter
          (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ t) := by
    ext p
    simp [stLT, pairFinset, and_comm]
  let swapEmbedding : Fin n × Fin n ↪ Fin n × Fin n :=
    { toFun := fun p => (p.2, p.1)
      inj' := by
        intro p q h
        cases p
        cases q
        simp at h
        simp [h.1, h.2] }
  have hmap :
      stGT.map swapEmbedding =
        (pairFinset n).filter
          (fun p : Fin n × Fin n => p.1 ∈ t ∧ p.2 ∈ s) := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
      simp [stGT] at hq
      rw [← hqp]
      simp [swapEmbedding, pairFinset, hq.1.1, hq.1.2, hq.2]
    · intro hp
      simp [pairFinset] at hp
      refine Finset.mem_map.mpr ⟨(p.2, p.1), ?_, ?_⟩
      · simp [stGT, hp.2.2, hp.2.1, hp.1]
      · simp [swapEmbedding]
  have hsecond :
      stGT.card =
        ((pairFinset n).filter
          (fun p : Fin n × Fin n => p.1 ∈ t ∧ p.2 ∈ s)).card := by
    rw [← hmap, Finset.card_map]
  have hsplit : s ×ˢ t = stLT ∪ stGT := by
    ext p
    constructor
    · intro hp
      have hps : p.1 ∈ s := (Finset.mem_product.mp hp).1
      have hpt : p.2 ∈ t := (Finset.mem_product.mp hp).2
      have hne : p.1 ≠ p.2 := by
        intro hp_eq
        have hp2s : p.2 ∈ s := by simpa [hp_eq] using hps
        exact (Finset.disjoint_left.mp hst) hp2s hpt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_union.mpr (Or.inl (by simp [stLT, hp, hlt]))
      · exact Finset.mem_union.mpr (Or.inr (by simp [stGT, hp, hgt]))
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).1
      · exact (Finset.mem_filter.mp hp).1
  have hdisj : Disjoint stLT stGT := by
    rw [Finset.disjoint_left]
    intro p hpLT hpGT
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpLT).2
    have hgt : p.2 < p.1 := (Finset.mem_filter.mp hpGT).2
    exact (not_lt_of_gt hgt) hlt
  have hcard :
      (s ×ˢ t).card = stLT.card + stGT.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  rw [← hfirst, ← hsecond]
  rw [← Finset.card_product]
  exact hcard.symm

/-- Number of unordered lollipop pairs, represented by `pairFinset n`, whose
first representative lies in cluster `a` and second representative lies in
cluster `b`.  The orientation is only the canonical `i < j` orientation of the
underlying unordered pair; later inter-cluster hypotheses add both directions. -/
def orientedClusterPairCountQ
    {n : Nat} (cluster : Fin n → Fin 4) (a b : Fin 4) : Rat :=
  (((pairFinset n).filter
    (fun p : Fin n × Fin n => cluster p.1 = a ∧ cluster p.2 = b)).card : Rat)

/-- Karlsson's individual-pair sum regrouped by oriented cluster labels. -/
def orientedKarlssonPairCountedCrossings
    {n : Nat} (cluster : Fin n → Fin 4) : Rat :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    karlssonClusterPairCrossing a b *
      orientedClusterPairCountQ cluster a b

theorem orientedClusterPairCountQ_eq_indicator_sum
    {n : Nat} (cluster : Fin n → Fin 4) (a b : Fin 4) :
    orientedClusterPairCountQ cluster a b =
      ∑ p ∈ pairFinset n,
        if cluster p.1 = a ∧ cluster p.2 = b then (1 : Rat) else 0 := by
  unfold orientedClusterPairCountQ
  rw [Finset.card_eq_sum_ones]
  simp

/-- Same-cluster oriented pair counts are determined by the cluster fiber
cardinality. -/
theorem orientedClusterPairCountQ_same_eq_fiber_choose
    {n : Nat} (cluster : Fin n → Fin 4) (r : Fin 4) :
    orientedClusterPairCountQ cluster r r =
      (((clusterFiber cluster r).card.choose 2 : Nat) : Rat) := by
  let s := clusterFiber cluster r
  have hnat := pairFinset_filter_mem_card (n := n) s
  have hrat :
      (((pairFinset n).filter
        (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ s)).card : Rat) =
        ((s.card.choose 2 : Nat) : Rat) := by
    exact_mod_cast hnat
  simpa [orientedClusterPairCountQ, clusterFiber, s] using hrat

/-- If a cluster fiber has rational size `m`, its same-cluster pair count is
`m choose 2`. -/
theorem orientedClusterPairCountQ_same_eq_binomTwoQ_of_card
    {n : Nat} {q : QuadVec n} {cluster : Fin n → Fin 4}
    (hcard :
      ∀ r : Fin 4,
        (((clusterFiber cluster r).card : Nat) : Rat) = quadEntry q r)
    (r : Fin 4) :
    orientedClusterPairCountQ cluster r r =
      binomTwoQ (quadEntry q r) := by
  rw [orientedClusterPairCountQ_same_eq_fiber_choose]
  unfold binomTwoQ
  rw [← hcard r]
  rw [Nat.cast_choose_two]

/-- Inter-cluster oriented pair counts are determined by the two cluster fiber
cardinalities. -/
theorem orientedClusterPairCountQ_inter_add_eq_fiber_mul
    {n : Nat} (cluster : Fin n → Fin 4) {a b : Fin 4}
    (hab : a ≠ b) :
    orientedClusterPairCountQ cluster a b +
      orientedClusterPairCountQ cluster b a =
        (((clusterFiber cluster a).card *
          (clusterFiber cluster b).card : Nat) : Rat) := by
  let s := clusterFiber cluster a
  let t := clusterFiber cluster b
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i his hit
    have hia : cluster i = a := by
      simpa [s, clusterFiber] using his
    have hib : cluster i = b := by
      simpa [t, clusterFiber] using hit
    exact hab (hia.symm.trans hib)
  have hnat := pairFinset_filter_inter_card (n := n) s t hdisj
  have hrat :
      (((pairFinset n).filter
          (fun p : Fin n × Fin n => p.1 ∈ s ∧ p.2 ∈ t)).card : Rat) +
        (((pairFinset n).filter
          (fun p : Fin n × Fin n => p.1 ∈ t ∧ p.2 ∈ s)).card : Rat) =
          (((s.card * t.card : Nat)) : Rat) := by
    exact_mod_cast hnat
  simpa [orientedClusterPairCountQ, clusterFiber, s, t] using hrat

/-- If two cluster fibers have rational sizes `m_a` and `m_b`, their unordered
inter-cluster pair count is `m_a * m_b`. -/
theorem orientedClusterPairCountQ_inter_add_eq_mul_of_card
    {n : Nat} {q : QuadVec n} {cluster : Fin n → Fin 4}
    (hcard :
      ∀ r : Fin 4,
        (((clusterFiber cluster r).card : Nat) : Rat) = quadEntry q r)
    {a b : Fin 4} (hab : a ≠ b) :
    orientedClusterPairCountQ cluster a b +
      orientedClusterPairCountQ cluster b a =
        quadEntry q a * quadEntry q b := by
  rw [orientedClusterPairCountQ_inter_add_eq_fiber_mul cluster hab]
  rw [Nat.cast_mul, hcard a, hcard b]

theorem clusteredKarlssonPairTableCrossings_eq_orientedPairCounted
    {n : Nat} (cluster : Fin n → Fin 4) :
    clusteredKarlssonPairTableCrossings cluster =
      orientedKarlssonPairCountedCrossings cluster := by
  unfold clusteredKarlssonPairTableCrossings pairSum
  unfold orientedKarlssonPairCountedCrossings
  simp_rw [orientedClusterPairCountQ_eq_indicator_sum]
  simp_rw [Finset.mul_sum]
  symm
  calc
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ p ∈ pairFinset n,
        karlssonClusterPairCrossing a b *
          (if cluster p.1 = a ∧ cluster p.2 = b then (1 : Rat) else 0))
        =
      ∑ a : Fin 4, ∑ p ∈ pairFinset n, ∑ b : Fin 4,
        karlssonClusterPairCrossing a b *
          (if cluster p.1 = a ∧ cluster p.2 = b then (1 : Rat) else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ =
      ∑ p ∈ pairFinset n, ∑ a : Fin 4, ∑ b : Fin 4,
        karlssonClusterPairCrossing a b *
          (if cluster p.1 = a ∧ cluster p.2 = b then (1 : Rat) else 0) := by
        rw [Finset.sum_comm]
    _ =
      ∑ p ∈ pairFinset n,
        karlssonClusterPairCrossing (cluster p.1) (cluster p.2) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Fintype.sum_eq_single (cluster p.1)]
        · rw [Fintype.sum_eq_single (cluster p.2)]
          · simp
          · intro b hb
            simp [hb.symm]
        · intro a ha
          rw [Fintype.sum_eq_zero]
          intro b
          simp [ha.symm]

/-- Pair-counted cluster witness.  Same-cluster counts are supplied directly;
for distinct cluster labels the two possible orientations in `pairFinset n`
are supplied as one unordered count. -/
structure PairCountedClusteredKarlssonTableWitness
    {n : Nat} (q : QuadVec n) where
  cluster : Fin n → Fin 4
  cluster_card_eq :
    ∀ r : Fin 4,
      (((Finset.univ : Finset (Fin n)).filter
        (fun i => cluster i = r)).card : Rat) = quadEntry q r
  same_pair_count_eq :
    ∀ r : Fin 4,
      orientedClusterPairCountQ cluster r r =
        binomTwoQ (quadEntry q r)
  inter_pair_count_eq_zero_one :
    orientedClusterPairCountQ cluster 0 1 +
      orientedClusterPairCountQ cluster 1 0 =
        quadEntry q 0 * quadEntry q 1
  inter_pair_count_eq_zero_two :
    orientedClusterPairCountQ cluster 0 2 +
      orientedClusterPairCountQ cluster 2 0 =
        quadEntry q 0 * quadEntry q 2
  inter_pair_count_eq_zero_three :
    orientedClusterPairCountQ cluster 0 3 +
      orientedClusterPairCountQ cluster 3 0 =
        quadEntry q 0 * quadEntry q 3
  inter_pair_count_eq_one_two :
    orientedClusterPairCountQ cluster 1 2 +
      orientedClusterPairCountQ cluster 2 1 =
        quadEntry q 1 * quadEntry q 2
  inter_pair_count_eq_one_three :
    orientedClusterPairCountQ cluster 1 3 +
      orientedClusterPairCountQ cluster 3 1 =
        quadEntry q 1 * quadEntry q 3
  inter_pair_count_eq_two_three :
    orientedClusterPairCountQ cluster 2 3 +
      orientedClusterPairCountQ cluster 3 2 =
        quadEntry q 2 * quadEntry q 3

namespace PairCountedClusteredKarlssonTableWitness

theorem orientedPairCounted_eq_table
    {n : Nat} {q : QuadVec n}
    (w : PairCountedClusteredKarlssonTableWitness q) :
    orientedKarlssonPairCountedCrossings w.cluster =
      karlssonClusterTableCrossingsOfQuad q := by
  unfold orientedKarlssonPairCountedCrossings
    karlssonClusterTableCrossingsOfQuad karlssonClusterTableCrossingsQ
    karlssonClusterPairCrossing karlssonInterClusterCrossing
  simp [Fin.sum_univ_four, w.same_pair_count_eq 0, w.same_pair_count_eq 1,
    w.same_pair_count_eq 2, w.same_pair_count_eq 3]
  nlinarith [w.inter_pair_count_eq_zero_one,
    w.inter_pair_count_eq_zero_two,
    w.inter_pair_count_eq_zero_three,
    w.inter_pair_count_eq_one_two,
    w.inter_pair_count_eq_one_three,
    w.inter_pair_count_eq_two_three]

theorem pairSum_eq_table
    {n : Nat} {q : QuadVec n}
    (w : PairCountedClusteredKarlssonTableWitness q) :
    clusteredKarlssonPairTableCrossings w.cluster =
      karlssonClusterTableCrossingsOfQuad q := by
  rw [clusteredKarlssonPairTableCrossings_eq_orientedPairCounted]
  exact w.orientedPairCounted_eq_table

end PairCountedClusteredKarlssonTableWitness

/-- A lighter cluster witness: same-cluster pair counts are not fields, because
Lean derives them from the fiber cardinalities.  The six inter-cluster counts
remain explicit finite counting obligations. -/
structure FiberCountedClusteredKarlssonTableWitness
    {n : Nat} (q : QuadVec n) where
  cluster : Fin n → Fin 4
  cluster_card_eq :
    ∀ r : Fin 4,
      (((clusterFiber cluster r).card : Nat) : Rat) = quadEntry q r
  inter_pair_count_eq_zero_one :
    orientedClusterPairCountQ cluster 0 1 +
      orientedClusterPairCountQ cluster 1 0 =
        quadEntry q 0 * quadEntry q 1
  inter_pair_count_eq_zero_two :
    orientedClusterPairCountQ cluster 0 2 +
      orientedClusterPairCountQ cluster 2 0 =
        quadEntry q 0 * quadEntry q 2
  inter_pair_count_eq_zero_three :
    orientedClusterPairCountQ cluster 0 3 +
      orientedClusterPairCountQ cluster 3 0 =
        quadEntry q 0 * quadEntry q 3
  inter_pair_count_eq_one_two :
    orientedClusterPairCountQ cluster 1 2 +
      orientedClusterPairCountQ cluster 2 1 =
        quadEntry q 1 * quadEntry q 2
  inter_pair_count_eq_one_three :
    orientedClusterPairCountQ cluster 1 3 +
      orientedClusterPairCountQ cluster 3 1 =
        quadEntry q 1 * quadEntry q 3
  inter_pair_count_eq_two_three :
    orientedClusterPairCountQ cluster 2 3 +
      orientedClusterPairCountQ cluster 3 2 =
        quadEntry q 2 * quadEntry q 3

namespace FiberCountedClusteredKarlssonTableWitness

/-- Add the derived same-cluster pair-count equations, obtaining the stronger
pair-counted witness interface. -/
def toPairCountedClusteredKarlssonTableWitness
    {n : Nat} {q : QuadVec n}
    (w : FiberCountedClusteredKarlssonTableWitness q) :
    PairCountedClusteredKarlssonTableWitness q where
  cluster := w.cluster
  cluster_card_eq := by
    intro r
    simpa [clusterFiber] using w.cluster_card_eq r
  same_pair_count_eq := by
    intro r
    exact orientedClusterPairCountQ_same_eq_binomTwoQ_of_card
      w.cluster_card_eq r
  inter_pair_count_eq_zero_one := w.inter_pair_count_eq_zero_one
  inter_pair_count_eq_zero_two := w.inter_pair_count_eq_zero_two
  inter_pair_count_eq_zero_three := w.inter_pair_count_eq_zero_three
  inter_pair_count_eq_one_two := w.inter_pair_count_eq_one_two
  inter_pair_count_eq_one_three := w.inter_pair_count_eq_one_three
  inter_pair_count_eq_two_three := w.inter_pair_count_eq_two_three

theorem pairSum_eq_table
    {n : Nat} {q : QuadVec n}
    (w : FiberCountedClusteredKarlssonTableWitness q) :
    clusteredKarlssonPairTableCrossings w.cluster =
      karlssonClusterTableCrossingsOfQuad q :=
  w.toPairCountedClusteredKarlssonTableWitness.pairSum_eq_table

end FiberCountedClusteredKarlssonTableWitness

/-- Strongest finite-counting cluster witness in this file.  It supplies only
a cluster map whose four fibers have the desired cardinalities.  Lean derives
all four same-cluster counts and all six inter-cluster counts. -/
structure CardinalityClusteredKarlssonTableWitness
    {n : Nat} (q : QuadVec n) where
  cluster : Fin n → Fin 4
  cluster_card_eq :
    ∀ r : Fin 4,
      (((clusterFiber cluster r).card : Nat) : Rat) = quadEntry q r

namespace CardinalityClusteredKarlssonTableWitness

def toFiberCountedClusteredKarlssonTableWitness
    {n : Nat} {q : QuadVec n}
    (w : CardinalityClusteredKarlssonTableWitness q) :
    FiberCountedClusteredKarlssonTableWitness q where
  cluster := w.cluster
  cluster_card_eq := w.cluster_card_eq
  inter_pair_count_eq_zero_one :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)
  inter_pair_count_eq_zero_two :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)
  inter_pair_count_eq_zero_three :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)
  inter_pair_count_eq_one_two :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)
  inter_pair_count_eq_one_three :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)
  inter_pair_count_eq_two_three :=
    orientedClusterPairCountQ_inter_add_eq_mul_of_card
      w.cluster_card_eq (by decide)

def toPairCountedClusteredKarlssonTableWitness
    {n : Nat} {q : QuadVec n}
    (w : CardinalityClusteredKarlssonTableWitness q) :
    PairCountedClusteredKarlssonTableWitness q :=
  w.toFiberCountedClusteredKarlssonTableWitness.toPairCountedClusteredKarlssonTableWitness

theorem pairSum_eq_table
    {n : Nat} {q : QuadVec n}
    (w : CardinalityClusteredKarlssonTableWitness q) :
    clusteredKarlssonPairTableCrossings w.cluster =
      karlssonClusterTableCrossingsOfQuad q :=
  w.toFiberCountedClusteredKarlssonTableWitness.pairSum_eq_table

end CardinalityClusteredKarlssonTableWitness

/-- Every admissible quadruple has a cardinality-clustered witness; all finite
same/inter-cluster pair counts are then derived internally. -/
noncomputable def cardinalityClusteredKarlssonTableWitnessOfQuad
    {n : Nat} (q : QuadVec n) (hq : q ∈ quadVecs n) :
    CardinalityClusteredKarlssonTableWitness q where
  cluster := canonicalQuadCluster q hq
  cluster_card_eq := canonicalQuadCluster_card_eq q hq

/-- A sorted quadruple has the canonical cardinality-clustered witness. -/
noncomputable def cardinalityClusteredKarlssonTableWitnessOfSortedQuad
    {n : Nat} (q : QuadVec n) (hq : q ∈ sortedQuadVecs n) :
    CardinalityClusteredKarlssonTableWitness q :=
  cardinalityClusteredKarlssonTableWitnessOfQuad q (by
    rw [sortedQuadVecs, Finset.mem_filter] at hq
    exact hq.1)

/- A direct named Karlsson blow-up lower construction can be upgraded to the
cardinality-clustered interface: Lean supplies the canonical four-fiber cluster
map and proves its pair table is the closed lower crossing formula.  This is a
numeric counting refinement of the older interface. -/

/- Incremental named Karlsson blow-up lower data have the same canonical
cardinality-clustered finite counting refinement. -/

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Pairwise Karlsson lower construction data.

The clustered lower interfaces still let the construction supply an aggregate
crossing equality.  This file moves that boundary one step closer to the
geometry: the construction supplies a pairwise crossing table for the produced
arrangement, proves each unordered pair has the Karlsson cluster-table value,
and supplies ordered insertion-region data for that pair table.  Lean then
derives the aggregate Karlsson crossing total and the region equation.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

universe u

/-- Pairwise lower construction with only cardinality-clustered finite counting
data.  The aggregate crossing count is no longer an input: it is defined as
the pair sum of the supplied pairwise crossing table. -/
structure PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerData
    (P : TheoremOne.ProblemFamily.{u}) where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  cluster_witness :
    ∀ (n : Nat) (q : QuadVec n), q ∈ sortedQuadVecs n →
      CardinalityClusteredKarlssonTableWitness q
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_cluster :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        pair_cross n (arrangement n q hq) i j =
          karlssonClusterPairCrossing
            ((cluster_witness n q hq).cluster i)
            ((cluster_witness n q hq).cluster j)
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      OrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

namespace PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerData

/-- The aggregate crossing count induced by a pairwise lower table. -/
def crossings
    {P : TheoremOne.ProblemFamily.{u}}
    (h : PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerData P)
    (n : Nat) (A : P.Arrangement n) : Rat :=
  pairSum n (h.pair_cross n A)

end PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerData

/-- Monotone pairwise lower construction.  The construction supplies a
pairwise crossing table and only proves that each unordered pair has at least
the corresponding Karlsson cluster-table value.  This is enough for the lower
bound side once the ordered region recurrence is supplied. -/
structure PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerBoundData
    (P : TheoremOne.ProblemFamily.{u}) where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  cluster_witness :
    ∀ (n : Nat) (q : QuadVec n), q ∈ sortedQuadVecs n →
      CardinalityClusteredKarlssonTableWitness q
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_ge_cluster :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        karlssonClusterPairCrossing
            ((cluster_witness n q hq).cluster i)
            ((cluster_witness n q hq).cluster j) ≤
          pair_cross n (arrangement n q hq) i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      OrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

namespace PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerBoundData

/-- Aggregate crossing count induced by a monotone pairwise lower table. -/
def crossings
    {P : TheoremOne.ProblemFamily.{u}}
    (h : PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerBoundData P)
    (n : Nat) (A : P.Arrangement n) : Rat :=
  pairSum n (h.pair_cross n A)

end PairwiseCardinalityClusteredKarlssonBlowUpIncrementalLowerBoundData

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Indexed exact carrier certificates.

Concrete coordinate proofs often enumerate a pair carrier by an indexed family
`Fin k -> R2`.  The theorem stack, however, consumes `Finset` carrier
certificates.  This module records the reusable conversion from an injective
indexed enumeration whose image is exactly the primitive carrier intersection
to the local and pairwise carrier-crossing certificates used elsewhere.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ConstructionFormalization

open PrimitiveGeometry

noncomputable section

/-- The finite set underlying an indexed carrier enumeration. -/
def indexedCarrierFinset
    {bound : Nat} (points : Fin bound → R2) : Finset R2 :=
  Finset.univ.image points

/-- The finite carrier set assembled from the four primitive circle/ray
components of one pair. -/
def componentCarrierFinset
    (circleCircle circleRay rayCircle rayRay : Finset R2) : Finset R2 :=
  circleCircle ∪ circleRay ∪ rayCircle ∪ rayRay

/-- If the four component finsets are pairwise disjoint and have prescribed
cardinalities, then their carrier union has the sum of those cardinalities. -/
theorem componentCarrierFinset_card_eq_of_disjoint
    (circleCircle circleRay rayCircle rayRay : Finset R2)
    {cc cr rc rr : Nat}
    (hcc_cr : Disjoint circleCircle circleRay)
    (hcc_rc : Disjoint circleCircle rayCircle)
    (hcc_rr : Disjoint circleCircle rayRay)
    (hcr_rc : Disjoint circleRay rayCircle)
    (hcr_rr : Disjoint circleRay rayRay)
    (hrc_rr : Disjoint rayCircle rayRay)
    (hcc_card : circleCircle.card = cc)
    (hcr_card : circleRay.card = cr)
    (hrc_card : rayCircle.card = rc)
    (hrr_card : rayRay.card = rr) :
    (componentCarrierFinset
      circleCircle circleRay rayCircle rayRay).card = cc + cr + rc + rr := by
  classical
  have hcccr_rc : Disjoint (circleCircle ∪ circleRay) rayCircle := by
    rw [Finset.disjoint_left]
    intro p hp hprc
    rw [Finset.mem_union] at hp
    rcases hp with hpcc | hpcr
    · exact (Finset.disjoint_left.mp hcc_rc) hpcc hprc
    · exact (Finset.disjoint_left.mp hcr_rc) hpcr hprc
  have hcccrrc_rr : Disjoint (circleCircle ∪ circleRay ∪ rayCircle) rayRay := by
    rw [Finset.disjoint_left]
    intro p hp hprr
    rw [Finset.mem_union] at hp
    rcases hp with hpcccr | hprc
    · rw [Finset.mem_union] at hpcccr
      rcases hpcccr with hpcc | hpcr
      · exact (Finset.disjoint_left.mp hcc_rr) hpcc hprr
      · exact (Finset.disjoint_left.mp hcr_rr) hpcr hprr
    · exact (Finset.disjoint_left.mp hrc_rr) hprc hprr
  calc
    (componentCarrierFinset
        circleCircle circleRay rayCircle rayRay).card =
        (circleCircle ∪ circleRay ∪ rayCircle).card + rayRay.card := by
      rw [componentCarrierFinset]
      exact Finset.card_union_of_disjoint hcccrrc_rr
    _ = (circleCircle ∪ circleRay).card + rayCircle.card + rayRay.card := by
      rw [Finset.card_union_of_disjoint hcccr_rc]
    _ = circleCircle.card + circleRay.card + rayCircle.card + rayRay.card := by
      rw [Finset.card_union_of_disjoint hcc_cr]
    _ = cc + cr + rc + rr := by
      omega

end

end ConstructionFormalization
end TheoremOneManuscript
end Lollipop

/-!
Karlsson four-base lower construction data.

The OEIS/Karlsson construction starts from four lollipops whose unordered
pair crossing table is

* one exceptional pair with `5` crossings;
* the other five inter-base pairs with `7` crossings.

This file makes that base table explicit and separates it from the later
local blow-up/perturbation certificate.  Lean proves that a construction whose
copies inherit this four-base table supplies the pairwise lower interface, and
hence the already-proved Karlsson lower polynomial.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

universe u

open BigOperators

/-- The exact pair table for the four Karlsson base lollipops.  It is the
same symmetric table later used by the cluster blow-up: same-cluster pairs
have value `4`, the exceptional base pair `(0,1)` has value `5`, and the
remaining inter-base pairs have value `7`. -/
def karlssonBasePairCrossing (a b : Fin 4) : Rat :=
  karlssonClusterPairCrossing a b

@[simp] theorem karlssonBasePairCrossing_same (a : Fin 4) :
    karlssonBasePairCrossing a a = 4 := by
  simp [karlssonBasePairCrossing, karlssonClusterPairCrossing]

@[simp] theorem karlssonBasePairCrossing_zero_one :
    karlssonBasePairCrossing (0 : Fin 4) (1 : Fin 4) = 5 := by
  norm_num [karlssonBasePairCrossing, karlssonClusterPairCrossing]

@[simp] theorem karlssonBasePairCrossing_zero_two :
    karlssonBasePairCrossing (0 : Fin 4) (2 : Fin 4) = 7 := by
  decide

@[simp] theorem karlssonBasePairCrossing_zero_three :
    karlssonBasePairCrossing (0 : Fin 4) (3 : Fin 4) = 7 := by
  decide

@[simp] theorem karlssonBasePairCrossing_one_two :
    karlssonBasePairCrossing (1 : Fin 4) (2 : Fin 4) = 7 := by
  decide

@[simp] theorem karlssonBasePairCrossing_one_three :
    karlssonBasePairCrossing (1 : Fin 4) (3 : Fin 4) = 7 := by
  decide

@[simp] theorem karlssonBasePairCrossing_two_three :
    karlssonBasePairCrossing (2 : Fin 4) (3 : Fin 4) = 7 := by
  decide

/-- A concrete four-base pair table certified by the six visible unordered
Karlsson values plus symmetry.  This is closer to the manuscript table than
the theorem-facing universal `∀ a b, a ≠ b` field. -/
structure KarlssonBaseSixPairTableCertificate
    (baseCross : Fin 4 → Fin 4 → Rat) where
  symm : ∀ a b : Fin 4, baseCross a b = baseCross b a
  zero_one : baseCross (0 : Fin 4) (1 : Fin 4) = 5
  zero_two : baseCross (0 : Fin 4) (2 : Fin 4) = 7
  zero_three : baseCross (0 : Fin 4) (3 : Fin 4) = 7
  one_two : baseCross (1 : Fin 4) (2 : Fin 4) = 7
  one_three : baseCross (1 : Fin 4) (3 : Fin 4) = 7
  two_three : baseCross (2 : Fin 4) (3 : Fin 4) = 7

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Direct finite-carrier savings.

`PairComponentSavings` is useful when a route proof lowers independent caps on
the four components `circle-circle`, `circle-ray`, `ray-circle`, and
`ray-ray`.  Some geometric arguments, especially close-pair radial arguments,
can be inherently coupled across components.  This file records the weaker
direct interface: every finite subset of the whole lifted carrier
intersection has bounded cardinality.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- Direct finite-cardinality savings for the whole lifted carrier
intersection of one lollipop pair. -/
structure PairCarrierSavings
    (L M : EuclideanLollipop) (bound : Nat) where
  carrier_card_le :
    ∀ S : Finset EuclideanR2,
      (∀ p ∈ S, p ∈ euclideanPairIntersectionSet L M) →
        S.card ≤ bound

namespace PairCarrierSavings

/-- Apply a direct carrier-savings certificate to a finite witness. -/
theorem card_le
    {L M : EuclideanLollipop} {bound : Nat}
    (B : PairCarrierSavings L M bound)
    (S : Finset EuclideanR2)
    (hS : ∀ p ∈ S, p ∈ euclideanPairIntersectionSet L M) :
    S.card ≤ bound :=
  B.carrier_card_le S hS

/-- A stronger direct whole-carrier savings bound can be weakened to any
larger bound. -/
def mono
    {L M : EuclideanLollipop} {bound bound' : Nat}
    (B : PairCarrierSavings L M bound)
    (hle : bound ≤ bound') :
    PairCarrierSavings L M bound' where
  carrier_card_le := by
    intro S hS
    exact le_trans (B.card_le S hS) hle

end PairCarrierSavings

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
The OEIS/Karlsson four-lollipop coordinate base.

This file records the coordinate data from the OEIS note:

* `Q0 = Qoppa.from_anchor(0, 0, 200, 0)`;
* `Q1 = Qoppa.from_center(0.45, 0.4, 0.55, -0.01)`;
* `Q2 = Qoppa.from_anchor(1.15, 0.65, 100, -(pi/2 + pi/7.5))`;
* `Q3 = Qoppa.from_anchor(1.0488116827495215, -0.05, 100,
    pi/2 + pi/30)`.

The file does not assert the difficult intersection calculation for free:
`KarlssonOEISBaseCoordinateCrossingCertificate` is the finite
carrier-intersection certificate type for these exact four coordinate
lollipops.  The complete formalization folder constructs this certificate
from six local pair certificates.  This file proves the finite
region-insertion arithmetic for the certified `5,7,7,7,7,7` base table.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ExplicitInputs

open PrimitiveGeometry
open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- Normalized direction for the OEIS `-0.01` bearing. -/
noncomputable def normalizedMinusPoint01 : ℝ :=
  1 - (1 / 100 : ℝ) / (2 * Real.pi)

theorem normalizedMinusPoint01_nonneg :
    0 ≤ normalizedMinusPoint01 := by
  unfold normalizedMinusPoint01
  have hden : 0 < 2 * Real.pi := by positivity
  have hfrac : (1 / 100 : ℝ) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_iff₀ hden]
    nlinarith [Real.pi_gt_three]
  linarith

theorem normalizedMinusPoint01_lt_one :
    normalizedMinusPoint01 < 1 := by
  unfold normalizedMinusPoint01
  have hfrac : 0 < (1 / 100 : ℝ) / (2 * Real.pi) := by positivity
  linarith

/-- `Q0` from the OEIS/Karlsson coordinate note. -/
noncomputable def karlssonOEISQ0 : EuclideanLollipop :=
  EuclideanLollipop.fromAnchor
    (point2 0 0) 200 0 0
    (by norm_num) (by norm_num) (by norm_num)

/-- `Q1` from the OEIS/Karlsson coordinate note. -/
noncomputable def karlssonOEISQ1 : EuclideanLollipop :=
  EuclideanLollipop.fromCenter
    (point2 (45 / 100) (4 / 10)) (55 / 100) (-(1 / 100))
    normalizedMinusPoint01
    (by norm_num) normalizedMinusPoint01_nonneg
    normalizedMinusPoint01_lt_one

/-- The OEIS angle `-(pi/2 + pi/7.5)`, written without decimal division. -/
noncomputable def karlssonOEISQ2Theta : ℝ :=
  -(Real.pi / 2 + 2 * Real.pi / 15)

/-- `Q2` from the OEIS/Karlsson coordinate note. -/
noncomputable def karlssonOEISQ2 : EuclideanLollipop :=
  EuclideanLollipop.fromAnchor
    (point2 (115 / 100) (65 / 100)) 100 karlssonOEISQ2Theta
    (41 / 60)
    (by norm_num) (by norm_num) (by norm_num)

/-- The OEIS angle `pi/2 + pi/30`. -/
noncomputable def karlssonOEISQ3Theta : ℝ :=
  Real.pi / 2 + Real.pi / 30

/-- The decimal `1.0488116827495215` from the OEIS coordinate note, recorded
as an exact rational. -/
noncomputable def karlssonOEISQ3AnchorX : ℝ :=
  (10488116827495215 : ℝ) / 10000000000000000

/-- `Q3` from the OEIS/Karlsson coordinate note. -/
noncomputable def karlssonOEISQ3 : EuclideanLollipop :=
  EuclideanLollipop.fromAnchor
    (point2 karlssonOEISQ3AnchorX (-(5 / 100))) 100
    karlssonOEISQ3Theta (4 / 15)
    (by norm_num) (by norm_num) (by norm_num)

/-- The four exact coordinate lollipops in the OEIS/Karlsson base
arrangement. -/
noncomputable def karlssonOEISBaseArrangement :
    EuclideanLollipopArrangement 4 where
  lollipop
    | 0 => karlssonOEISQ0
    | 1 => karlssonOEISQ1
    | 2 => karlssonOEISQ2
    | 3 => karlssonOEISQ3

@[simp] theorem karlssonOEISBaseArrangement_zero :
    karlssonOEISBaseArrangement.lollipop 0 = karlssonOEISQ0 := rfl

@[simp] theorem karlssonOEISBaseArrangement_one :
    karlssonOEISBaseArrangement.lollipop 1 = karlssonOEISQ1 := rfl

@[simp] theorem karlssonOEISBaseArrangement_two :
    karlssonOEISBaseArrangement.lollipop 2 = karlssonOEISQ2 := rfl

@[simp] theorem karlssonOEISBaseArrangement_three :
    karlssonOEISBaseArrangement.lollipop 3 = karlssonOEISQ3 := rfl

/-- One pair of the exact OEIS/Karlsson base-coordinate crossing certificate. -/
structure KarlssonOEISBasePairCoordinateCrossingCertificate
    (i j : Fin 4) (hij : i < j) where
  crossingPoints : Finset PrimitiveGeometry.R2
  crossingPoints_spec :
    (crossingPoints : Set PrimitiveGeometry.R2) =
      karlssonOEISBaseArrangement.pairIntersectionSet i j
  cross_eq_card :
    karlssonBasePairCrossing i j = (crossingPoints.card : Rat)

/-- Six independent pair certificates for the exact OEIS/Karlsson base
arrangement.  This is a more modular replacement boundary for the all-at-once
`PairwiseCarrierCrossingData` certificate above. -/
structure KarlssonOEISBaseSixPairCoordinateCrossingCertificate where
  pair01 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (0 : Fin 4) (1 : Fin 4) (by decide)
  pair02 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (0 : Fin 4) (2 : Fin 4) (by decide)
  pair03 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (0 : Fin 4) (3 : Fin 4) (by decide)
  pair12 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (1 : Fin 4) (2 : Fin 4) (by decide)
  pair13 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (1 : Fin 4) (3 : Fin 4) (by decide)
  pair23 :
    KarlssonOEISBasePairCoordinateCrossingCertificate
      (2 : Fin 4) (3 : Fin 4) (by decide)

namespace KarlssonOEISBaseSixPairCoordinateCrossingCertificate

/-- The finite crossing-point set selected from the six explicit pair
certificates.  It is only used with proofs `i < j`; the final `empty` branch is
for impossible or unordered pairs. -/
noncomputable def crossingPoints
    (C : KarlssonOEISBaseSixPairCoordinateCrossingCertificate)
    (i j : Fin 4) : Finset PrimitiveGeometry.R2 :=
  if i = (0 : Fin 4) ∧ j = (1 : Fin 4) then
    C.pair01.crossingPoints
  else if i = (0 : Fin 4) ∧ j = (2 : Fin 4) then
    C.pair02.crossingPoints
  else if i = (0 : Fin 4) ∧ j = (3 : Fin 4) then
    C.pair03.crossingPoints
  else if i = (1 : Fin 4) ∧ j = (2 : Fin 4) then
    C.pair12.crossingPoints
  else if i = (1 : Fin 4) ∧ j = (3 : Fin 4) then
    C.pair13.crossingPoints
  else if i = (2 : Fin 4) ∧ j = (3 : Fin 4) then
    C.pair23.crossingPoints
  else
    ∅

end KarlssonOEISBaseSixPairCoordinateCrossingCertificate

end ExplicitInputs
end TheoremOneManuscript
end Lollipop

/-!
Named Lean endpoints for the manuscript lemmas used in Theorem 1.

The statements here are wrappers around the detailed formalization.  They make
the proof DAG visible at manuscript scale: region equation, forced close and
intriguing pairs, generic carrier-component counting, component savings,
colored Turan, and the matrix theorem.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace FormalizedProof

universe u

open TheoremOneEndToEnd

/-- Modular six-pair form of the exact OEIS/Karlsson base-coordinate
certificate. -/
abbrev KarlssonOEISBaseSixPairCoordinateCrossingCertificate : Type :=
  ExplicitInputs.KarlssonOEISBaseSixPairCoordinateCrossingCertificate

end FormalizedProof
end TheoremOneManuscript
end Lollipop

/-!
Automatic-carrier cardinality lower bounds from explicit points.

The strongest current lower boundary asks the construction to prove lower
cardinality bounds on the automatic finite carrier witnesses.  This module
turns explicit indexed carrier points into exactly those bounds.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace ConstructionFormalization

open PrimitiveGeometry

universe u

noncomputable section

/-- The Nat-valued canonical Karlsson lower-table entry for one pair in a
sorted quadruple, using Lean's canonical sorted-quad cluster witness. -/
def canonicalKarlssonLowerSize
    {n : Nat} (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) : Nat :=
  ExplicitInputs.karlssonClusterPairCrossingNat
    ((ExplicitInputs.cardinalityClusteredKarlssonTableWitnessOfSortedQuad
      q hq).cluster i)
    ((ExplicitInputs.cardinalityClusteredKarlssonTableWitnessOfSortedQuad
      q hq).cluster j)

/-- The canonical rational lower table used by the theorem-facing exact-carrier
boundary.  Increasing entries are the canonical Karlsson `4/5/7` sizes and
non-increasing entries are `0`, matching the pair-sum convention. -/
def canonicalKarlssonLowerTable
    {n : Nat} (q : QuadVec n) (hq : q ∈ sortedQuadVecs n) :
    Fin n → Fin n → Rat :=
  fun i j =>
    if i < j then
      (canonicalKarlssonLowerSize q hq i j : Rat)
    else
      0

/-- Canonical lower certificate whose local lower data are split into four
component-indexed point families.

Unlike the exact component-finset boundaries below, this lower-bound endpoint
does not ask the construction to cover the whole primitive carrier.  It only
asks for enough distinct points lying in the four component intersections.
Pairwise disjointness of the four indexed images and the component-size sum
let Lean enumerate their union as the canonical indexed lower-point family. -/
structure StepwiseCanonicalKarlssonComponentIndexedPointLowerCertificate
    (P : TheoremOne.ProblemFamily.{u}) : Type u where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  primitive_arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      EuclideanLollipopArrangement n
  spheres_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanSphere
            ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius ≠
          euclideanSphere
            ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius
  rayLines_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanRayLine ((primitive_arrangement n q hq).lollipop i) ≠
          euclideanRayLine ((primitive_arrangement n q hq).lollipop j)
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_automatic :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      pair_cross n (arrangement n q hq) =
        CompleteFormalization.FiniteCarrier.automaticCarrierCrossingTable
          (primitive_arrangement n q hq)
          (spheres_distinct n q hq)
          (rayLines_distinct n q hq)
  circle_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_circle_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (circle_circle_size n q hq i j hij) → R2
  circle_ray_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (circle_ray_size n q hq i j hij) → R2
  ray_circle_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (ray_circle_size n q hq i j hij) → R2
  ray_ray_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (ray_ray_size n q hq i j hij) → R2
  circle_circle_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (circle_circle_points n q hq i j hij)
  circle_ray_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (circle_ray_points n q hq i j hij)
  ray_circle_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (ray_circle_points n q hq i j hij)
  ray_ray_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (ray_ray_points n q hq i j hij)
  circle_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (circle_circle_size n q hq i j hij),
          circle_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop i).center
                ((primitive_arrangement n q hq).lollipop i).radius ∧
            circle_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop j).center
                ((primitive_arrangement n q hq).lollipop j).radius
  circle_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (circle_ray_size n q hq i j hij),
          circle_ray_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop i).center
                ((primitive_arrangement n q hq).lollipop i).radius ∧
            circle_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop j).anchor
                ((primitive_arrangement n q hq).lollipop j).rayDirection
  ray_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (ray_circle_size n q hq i j hij),
          ray_circle_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop i).anchor
                ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
            ray_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop j).center
                ((primitive_arrangement n q hq).lollipop j).radius
  ray_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (ray_ray_size n q hq i j hij),
          ray_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop i).anchor
                ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
            ray_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop j).anchor
                ((primitive_arrangement n q hq).lollipop j).rayDirection
  disjoint_circle_circle_circle_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
  disjoint_circle_circle_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
  disjoint_circle_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  disjoint_circle_ray_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
  disjoint_circle_ray_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  disjoint_ray_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  component_size_sum :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        circle_circle_size n q hq i j hij +
          circle_ray_size n q hq i j hij +
          ray_circle_size n q hq i j hij +
          ray_ray_size n q hq i j hij =
            canonicalKarlssonLowerSize q hq i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      StepwiseOrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

/-- Canonical finite-carrier lower certificate whose exact carrier equality is
proved from membership plus exhaustive component coverage.

For each increasing pair, the construction supplies a finite primitive carrier
set, proves every listed point is in the pair carrier, covers each of the four
circle/ray component cases, and computes the cardinality as the canonical
Nat-valued Karlsson `4/5/7` size.  Lean derives the exact carrier equality
needed by `StepwiseCanonicalKarlssonFinsetExactCarrierLowerCertificate`. -/
structure StepwiseCanonicalKarlssonComponentCoveredFinsetLowerCertificate
    (P : TheoremOne.ProblemFamily.{u}) : Type u where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  primitive_arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      EuclideanLollipopArrangement n
  spheres_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanSphere
            ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius ≠
          euclideanSphere
            ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius
  rayLines_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanRayLine ((primitive_arrangement n q hq).lollipop i) ≠
          euclideanRayLine ((primitive_arrangement n q hq).lollipop j)
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_canonical_table :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      pair_cross n (arrangement n q hq) =
        canonicalKarlssonLowerTable q hq
  carrier_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  carrier_finset_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ p : R2, p ∈ carrier_finset n q hq i j hij →
          p ∈ (primitive_arrangement n q hq).pairIntersectionSet i j
  carrier_finset_covers_circle_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ carrier_finset n q hq i j hij
  carrier_finset_covers_circle_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ carrier_finset n q hq i j hij
  carrier_finset_covers_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ carrier_finset n q hq i j hij
  carrier_finset_covers_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ carrier_finset n q hq i j hij
  carrier_finset_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (carrier_finset n q hq i j hij).card =
          canonicalKarlssonLowerSize q hq i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      StepwiseOrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

/-- Canonical finite-carrier lower certificate whose data are separated by
the four primitive circle/ray components.

For each increasing pair, the construction supplies four component finsets,
proves membership and coverage for the corresponding circle-circle,
circle-ray, ray-circle, and ray-ray components, and computes the cardinality
of their union as the canonical Nat-valued Karlsson `4/5/7` size.  Lean
assembles the carrier finset and derives the exact carrier equality. -/
structure StepwiseCanonicalKarlssonComponentFinsetLowerCertificate
    (P : TheoremOne.ProblemFamily.{u}) : Type u where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  primitive_arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      EuclideanLollipopArrangement n
  spheres_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanSphere
            ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius ≠
          euclideanSphere
            ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius
  rayLines_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanRayLine ((primitive_arrangement n q hq).lollipop i) ≠
          euclideanRayLine ((primitive_arrangement n q hq).lollipop j)
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_canonical_table :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      pair_cross n (arrangement n q hq) =
        canonicalKarlssonLowerTable q hq
  circle_circle_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  circle_ray_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  ray_circle_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  ray_ray_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  circle_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circle_circle_finset n q hq i j hij →
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
              ((primitive_arrangement n q hq).lollipop i).radius ∧
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
              ((primitive_arrangement n q hq).lollipop j).radius
  circle_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circle_ray_finset n q hq i j hij →
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
              ((primitive_arrangement n q hq).lollipop i).radius ∧
          p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
              ((primitive_arrangement n q hq).lollipop j).rayDirection
  ray_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ ray_circle_finset n q hq i j hij →
          p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
              ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
              ((primitive_arrangement n q hq).lollipop j).radius
  ray_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ ray_ray_finset n q hq i j hij →
          p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
              ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
          p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
              ((primitive_arrangement n q hq).lollipop j).rayDirection
  circle_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ circle_circle_finset n q hq i j hij
  circle_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ circle_ray_finset n q hq i j hij
  ray_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ ray_circle_finset n q hq i j hij
  ray_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ ray_ray_finset n q hq i j hij
  carrier_finset_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (componentCarrierFinset
          (circle_circle_finset n q hq i j hij)
          (circle_ray_finset n q hq i j hij)
          (ray_circle_finset n q hq i j hij)
          (ray_ray_finset n q hq i j hij)).card =
          canonicalKarlssonLowerSize q hq i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      StepwiseOrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

/-- Canonical component-finset lower certificate where Lean derives the union
cardinality from pairwise disjointness and individual component counts. -/
structure StepwiseCanonicalKarlssonDisjointComponentFinsetLowerCertificate
    (P : TheoremOne.ProblemFamily.{u}) : Type u where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  primitive_arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      EuclideanLollipopArrangement n
  spheres_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanSphere
            ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius ≠
          euclideanSphere
            ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius
  rayLines_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanRayLine ((primitive_arrangement n q hq).lollipop i) ≠
          euclideanRayLine ((primitive_arrangement n q hq).lollipop j)
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_canonical_table :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      pair_cross n (arrangement n q hq) =
        canonicalKarlssonLowerTable q hq
  circle_circle_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  circle_ray_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  ray_circle_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  ray_ray_finset :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Finset R2
  circle_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circle_circle_finset n q hq i j hij →
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
              ((primitive_arrangement n q hq).lollipop i).radius ∧
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
              ((primitive_arrangement n q hq).lollipop j).radius
  circle_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circle_ray_finset n q hq i j hij →
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
              ((primitive_arrangement n q hq).lollipop i).radius ∧
          p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
              ((primitive_arrangement n q hq).lollipop j).rayDirection
  ray_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ ray_circle_finset n q hq i j hij →
          p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
              ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
          p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
              ((primitive_arrangement n q hq).lollipop j).radius
  ray_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ ray_ray_finset n q hq i j hij →
          p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
              ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
          p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
              ((primitive_arrangement n q hq).lollipop j).rayDirection
  circle_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ circle_circle_finset n q hq i j hij
  circle_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ circle_ray_finset n q hq i j hij
  ray_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          p ∈ ray_circle_finset n q hq i j hij
  ray_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          p ∈ ray_ray_finset n q hq i j hij
  disjoint_circle_circle_circle_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (circle_circle_finset n q hq i j hij)
          (circle_ray_finset n q hq i j hij)
  disjoint_circle_circle_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (circle_circle_finset n q hq i j hij)
          (ray_circle_finset n q hq i j hij)
  disjoint_circle_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (circle_circle_finset n q hq i j hij)
          (ray_ray_finset n q hq i j hij)
  disjoint_circle_ray_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (circle_ray_finset n q hq i j hij)
          (ray_circle_finset n q hq i j hij)
  disjoint_circle_ray_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (circle_ray_finset n q hq i j hij)
          (ray_ray_finset n q hq i j hij)
  disjoint_ray_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (ray_circle_finset n q hq i j hij)
          (ray_ray_finset n q hq i j hij)
  circle_circle_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (circle_circle_finset n q hq i j hij).card =
          circle_circle_size n q hq i j hij
  circle_ray_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (circle_ray_finset n q hq i j hij).card =
          circle_ray_size n q hq i j hij
  ray_circle_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (ray_circle_finset n q hq i j hij).card =
          ray_circle_size n q hq i j hij
  ray_ray_card :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        (ray_ray_finset n q hq i j hij).card =
          ray_ray_size n q hq i j hij
  component_size_sum :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        circle_circle_size n q hq i j hij +
          circle_ray_size n q hq i j hij +
          ray_circle_size n q hq i j hij +
          ray_ray_size n q hq i j hij =
            canonicalKarlssonLowerSize q hq i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      StepwiseOrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

/-- Canonical lower certificate where each component finset is generated from
an injective indexed list of concrete component points.

This is the coordinate-facing refinement of the disjoint component boundary:
the construction enumerates the four circle/ray components separately, proves
membership and coverage for each component, proves that the four images are
pairwise disjoint, and supplies the component-size sum.  Lean turns the
indexed images into finite component sets and derives all component
cardinality fields. -/
structure StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate
    (P : TheoremOne.ProblemFamily.{u}) : Type u where
  arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      P.Arrangement n
  primitive_arrangement :
    ∀ n : Nat, (q : QuadVec n) → q ∈ sortedQuadVecs n →
      EuclideanLollipopArrangement n
  spheres_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanSphere
            ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius ≠
          euclideanSphere
            ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius
  rayLines_distinct :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, i < j →
        euclideanRayLine ((primitive_arrangement n q hq).lollipop i) ≠
          euclideanRayLine ((primitive_arrangement n q hq).lollipop j)
  pair_cross :
    ∀ n : Nat, P.Arrangement n → Fin n → Fin n → Rat
  pair_cross_eq_canonical_table :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      pair_cross n (arrangement n q hq) =
        canonicalKarlssonLowerTable q hq
  circle_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_circle_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  ray_ray_size :
    ∀ (n : Nat) (q : QuadVec n) (_hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ _hij : i < j, Nat
  circle_circle_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (circle_circle_size n q hq i j hij) → R2
  circle_ray_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (circle_ray_size n q hq i j hij) → R2
  ray_circle_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (ray_circle_size n q hq i j hij) → R2
  ray_ray_points :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Fin (ray_ray_size n q hq i j hij) → R2
  circle_circle_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (circle_circle_points n q hq i j hij)
  circle_ray_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (circle_ray_points n q hq i j hij)
  ray_circle_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (ray_circle_points n q hq i j hij)
  ray_ray_injective :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Function.Injective (ray_ray_points n q hq i j hij)
  circle_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (circle_circle_size n q hq i j hij),
          circle_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop i).center
                ((primitive_arrangement n q hq).lollipop i).radius ∧
            circle_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop j).center
                ((primitive_arrangement n q hq).lollipop j).radius
  circle_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (circle_ray_size n q hq i j hij),
          circle_ray_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop i).center
                ((primitive_arrangement n q hq).lollipop i).radius ∧
            circle_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop j).anchor
                ((primitive_arrangement n q hq).lollipop j).rayDirection
  ray_circle_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (ray_circle_size n q hq i j hij),
          ray_circle_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop i).anchor
                ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
            ray_circle_points n q hq i j hij k ∈
              circleSet ((primitive_arrangement n q hq).lollipop j).center
                ((primitive_arrangement n q hq).lollipop j).radius
  ray_ray_mem :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        ∀ k : Fin (ray_ray_size n q hq i j hij),
          ray_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop i).anchor
                ((primitive_arrangement n q hq).lollipop i).rayDirection ∧
            ray_ray_points n q hq i j hij k ∈
              raySet ((primitive_arrangement n q hq).lollipop j).anchor
                ((primitive_arrangement n q hq).lollipop j).rayDirection
  circle_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          ∃ k : Fin (circle_circle_size n q hq i j hij),
            circle_circle_points n q hq i j hij k = p
  circle_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop i).center
            ((primitive_arrangement n q hq).lollipop i).radius →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          ∃ k : Fin (circle_ray_size n q hq i j hij),
            circle_ray_points n q hq i j hij k = p
  ray_circle_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ circleSet ((primitive_arrangement n q hq).lollipop j).center
            ((primitive_arrangement n q hq).lollipop j).radius →
          ∃ k : Fin (ray_circle_size n q hq i j hij),
            ray_circle_points n q hq i j hij k = p
  ray_ray_cover :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j, ∀ p : R2,
        p ∈ raySet ((primitive_arrangement n q hq).lollipop i).anchor
            ((primitive_arrangement n q hq).lollipop i).rayDirection →
        p ∈ raySet ((primitive_arrangement n q hq).lollipop j).anchor
            ((primitive_arrangement n q hq).lollipop j).rayDirection →
          ∃ k : Fin (ray_ray_size n q hq i j hij),
            ray_ray_points n q hq i j hij k = p
  disjoint_circle_circle_circle_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
  disjoint_circle_circle_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
  disjoint_circle_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  disjoint_circle_ray_ray_circle :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
  disjoint_circle_ray_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (circle_ray_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  disjoint_ray_circle_ray_ray :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        Disjoint
          (indexedCarrierFinset (ray_circle_points n q hq i j hij))
          (indexedCarrierFinset (ray_ray_points n q hq i j hij))
  component_size_sum :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      ∀ i j : Fin n, ∀ hij : i < j,
        circle_circle_size n q hq i j hij +
          circle_ray_size n q hq i j hij +
          ray_circle_size n q hq i j hij +
          ray_ray_size n q hq i j hij =
            canonicalKarlssonLowerSize q hq i j
  region_increment :
    ∀ (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n),
      StepwiseOrderedIncrementalPairRegionData n
        (P.region n (arrangement n q hq))
        (pair_cross n (arrangement n q hq))

namespace StepwiseCanonicalKarlssonComponentFinsetLowerCertificate

/-- The carrier finset assembled from the four construction-supplied component
finsets. -/
def carrier_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h : StepwiseCanonicalKarlssonComponentFinsetLowerCertificate P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  componentCarrierFinset
    (h.circle_circle_finset n q hq i j hij)
    (h.circle_ray_finset n q hq i j hij)
    (h.ray_circle_finset n q hq i j hij)
    (h.ray_ray_finset n q hq i j hij)

end StepwiseCanonicalKarlssonComponentFinsetLowerCertificate

namespace StepwiseCanonicalKarlssonDisjointComponentFinsetLowerCertificate

/-- The carrier finset assembled from the four disjoint construction-supplied
component finsets. -/
def carrier_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h : StepwiseCanonicalKarlssonDisjointComponentFinsetLowerCertificate P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  componentCarrierFinset
    (h.circle_circle_finset n q hq i j hij)
    (h.circle_ray_finset n q hq i j hij)
    (h.ray_circle_finset n q hq i j hij)
    (h.ray_ray_finset n q hq i j hij)

/-- Pairwise disjointness and the four component cardinalities compute the
canonical lower carrier size. -/
theorem carrier_finset_card
    {P : TheoremOne.ProblemFamily.{u}}
    (h : StepwiseCanonicalKarlssonDisjointComponentFinsetLowerCertificate P)
    {n : Nat} {q : QuadVec n} {hq : q ∈ sortedQuadVecs n}
    {i j : Fin n} (hij : i < j) :
    (h.carrier_finset n q hq i j hij).card =
      canonicalKarlssonLowerSize q hq i j := by
  unfold carrier_finset
  calc
    (componentCarrierFinset
        (h.circle_circle_finset n q hq i j hij)
        (h.circle_ray_finset n q hq i j hij)
        (h.ray_circle_finset n q hq i j hij)
        (h.ray_ray_finset n q hq i j hij)).card =
        h.circle_circle_size n q hq i j hij +
          h.circle_ray_size n q hq i j hij +
          h.ray_circle_size n q hq i j hij +
          h.ray_ray_size n q hq i j hij := by
      exact
        componentCarrierFinset_card_eq_of_disjoint
          (h.circle_circle_finset n q hq i j hij)
          (h.circle_ray_finset n q hq i j hij)
          (h.ray_circle_finset n q hq i j hij)
          (h.ray_ray_finset n q hq i j hij)
          (h.disjoint_circle_circle_circle_ray n q hq i j hij)
          (h.disjoint_circle_circle_ray_circle n q hq i j hij)
          (h.disjoint_circle_circle_ray_ray n q hq i j hij)
          (h.disjoint_circle_ray_ray_circle n q hq i j hij)
          (h.disjoint_circle_ray_ray_ray n q hq i j hij)
          (h.disjoint_ray_circle_ray_ray n q hq i j hij)
          (h.circle_circle_card n q hq i j hij)
          (h.circle_ray_card n q hq i j hij)
          (h.ray_circle_card n q hq i j hij)
          (h.ray_ray_card n q hq i j hij)
    _ = canonicalKarlssonLowerSize q hq i j := by
      exact h.component_size_sum n q hq i j hij

end StepwiseCanonicalKarlssonDisjointComponentFinsetLowerCertificate

namespace StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate

/-- The circle-circle component finset generated by the indexed component
points. -/
def circle_circle_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h :
      StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate
        P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  indexedCarrierFinset (h.circle_circle_points n q hq i j hij)

/-- The circle-ray component finset generated by the indexed component
points. -/
def circle_ray_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h :
      StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate
        P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  indexedCarrierFinset (h.circle_ray_points n q hq i j hij)

/-- The ray-circle component finset generated by the indexed component
points. -/
def ray_circle_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h :
      StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate
        P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  indexedCarrierFinset (h.ray_circle_points n q hq i j hij)

/-- The ray-ray component finset generated by the indexed component points. -/
def ray_ray_finset
    {P : TheoremOne.ProblemFamily.{u}}
    (h :
      StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate
        P)
    (n : Nat) (q : QuadVec n) (hq : q ∈ sortedQuadVecs n)
    (i j : Fin n) (hij : i < j) : Finset R2 :=
  indexedCarrierFinset (h.ray_ray_points n q hq i j hij)

end StepwiseCanonicalKarlssonIndexedDisjointComponentFinsetLowerCertificate

end

end ConstructionFormalization
end TheoremOneManuscript
end Lollipop

/-!
# Four-cluster blow-up

This file combines:

1. the exact rational four-lollipop base;
2. the corrected polynomial four-crossing family inside each cluster;
3. openness of all strict inter-cluster pair chambers;
4. genericization without changing any pair count;
5. the repository's existing finite cluster-cardinality algebra.

The result is a concrete `LowerCrossingRealization` for every admissible
quadruple, with no caller-supplied geometry certificate.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace Lower
namespace BlowUp

open Set BigOperators
open TheoremOneManuscript ExplicitInputs

/-- Canonical cluster label supplied by the existing finite equivalence. -/
def clusterOf {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n) :
    Fin n → Fin 4 :=
  canonicalQuadCluster q hq

@[simp] theorem clusterOf_eq_first {n : ℕ}
    (q : QuadVec n) (hq : q ∈ quadVecs n) (i : Fin n) :
    clusterOf q hq i = (quadClusterEquiv q hq i).1 := rfl

/-- Crossing code determined only by two base clusters. -/
def interClusterCode (r s : Fin 4) : StrictPairCode :=
  RationalBase.baseCode r s

/-- The numerical contribution of a base-cluster code is Karlsson's symmetric
`4/5/7` table for distinct clusters. -/
theorem interClusterCode_crossings
    {r s : Fin 4} (hrs : r ≠ s) :
    ((interClusterCode r s).crossings : ℚ) =
      karlssonClusterPairCrossing r s := by
  fin_cases r <;> fin_cases s <;>
    first
    | contradiction
    | norm_num [interClusterCode, RationalBase.baseCode,
        StrictPairCode.crossings, StrictPairCode.five,
        StrictPairCode.seven, StrictPairCode.swap,
        MixedCode.crossings, karlssonClusterPairCrossing]

@[simp] theorem strictPairCode_swap_swap (code : StrictPairCode) :
    code.swap.swap = code := by
  rcases code with ⟨left, right, rayRay⟩
  rfl

@[simp] theorem strictPairCode_four_swap_crossings :
    StrictPairCode.four.swap.crossings = 4 := by
  rfl

/-- A one-sided nonnegative interval inside an open neighborhood of `0`. -/
theorem exists_nonneg_interval_subset_of_isOpen
    {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ δ → x ∈ U := by
  rcases (Metric.isOpen_iff.mp hU 0 h0) with ⟨δ, hδ, hsub⟩
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x hx0 hx
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq]
  have habs : |x - 0| = x := by
    simpa using abs_of_nonneg hx0
  rw [habs]
  nlinarith

/-- A strict chamber for one ordered distinct base pair persists on a small
rectangle of polynomial perturbation parameters. -/
theorem exists_intercluster_radius (r s : Fin 4) (hrs : r ≠ s) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : ℝ, 0 ≤ u → u ≤ δ → 0 ≤ v → v ≤ δ →
        RealizesStrictPairCode (interClusterCode r s)
          (PolynomialFamily.around (RationalBase.base r) u)
          (PolynomialFamily.around (RationalBase.base s) v) := by
  have hbase : RealizesStrictPairCode (interClusterCode r s)
      (RationalBase.base r) (RationalBase.base s) := by
    change RealizesStrictPairCode (RationalBase.baseCode r s)
      (RationalBase.base r) (RationalBase.base s)
    exact RationalBase.base_realizes_code hrs
  rcases exists_pair_chamber_neighborhood hbase with
    ⟨U, V, hU, hV, hbaseU, hbaseV, hsub⟩
  have hpreU : IsOpen
      {t : ℝ | PolynomialFamily.around (RationalBase.base r) t ∈ U} :=
    hU.preimage (PolynomialFamily.continuous_around (RationalBase.base r))
  have hpreV : IsOpen
      {t : ℝ | PolynomialFamily.around (RationalBase.base s) t ∈ V} :=
    hV.preimage (PolynomialFamily.continuous_around (RationalBase.base s))
  have h0U : (0 : ℝ) ∈
      {t : ℝ | PolynomialFamily.around (RationalBase.base r) t ∈ U} := by
    simpa using hbaseU
  have h0V : (0 : ℝ) ∈
      {t : ℝ | PolynomialFamily.around (RationalBase.base s) t ∈ V} := by
    simpa using hbaseV
  rcases exists_nonneg_interval_subset_of_isOpen hpreU h0U with
    ⟨δU, hδU, hsubU⟩
  rcases exists_nonneg_interval_subset_of_isOpen hpreV h0V with
    ⟨δV, hδV, hsubV⟩
  refine ⟨min δU δV, lt_min hδU hδV, ?_⟩
  intro u v hu0 hu hv0 hv
  exact hsub
    (PolynomialFamily.around (RationalBase.base r) u)
    (hsubU u hu0 (le_trans hu (min_le_left _ _)))
    (PolynomialFamily.around (RationalBase.base s) v)
    (hsubV v hv0 (le_trans hv (min_le_right _ _)))

/-- Uniform inter-cluster chamber radius for all ordered distinct base pairs. -/
theorem exists_uniform_intercluster_radius :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1 : ℝ) / 4 ∧
      ∀ r s : Fin 4, r ≠ s →
      ∀ u v : ℝ, 0 ≤ u → u ≤ ε → 0 ≤ v → v ≤ ε →
        RealizesStrictPairCode (interClusterCode r s)
          (PolynomialFamily.around (RationalBase.base r) u)
          (PolynomialFamily.around (RationalBase.base s) v) := by
  classical
  let δ : Fin 4 → Fin 4 → ℝ := fun r s =>
    if h : r = s then 1 else Classical.choose (exists_intercluster_radius r s h)
  have hδpos : ∀ r s : Fin 4, 0 < δ r s := by
    intro r s
    by_cases h : r = s
    · simp [δ, h]
    · simpa [δ, h] using
        (Classical.choose_spec (exists_intercluster_radius r s h)).1
  have hnonempty : (Finset.univ : Finset (Fin 4 × Fin 4)).Nonempty := by
    simp
  let ε := min ((1 : ℝ) / 4)
    (Finset.univ.inf' hnonempty
      (fun p : Fin 4 × Fin 4 => δ p.1 p.2 / 2))
  have hinfpos :
      0 < Finset.univ.inf' hnonempty
        (fun p : Fin 4 × Fin 4 => δ p.1 p.2 / 2) := by
    rw [Finset.lt_inf'_iff hnonempty]
    intro p _hp
    exact half_pos (hδpos p.1 p.2)
  have hεpos : 0 < ε := by
    exact lt_min (by norm_num) hinfpos
  refine ⟨ε, hεpos, min_le_left _ _, ?_⟩
  intro r s hrs u v hu0 hu hv0 hv
  have hεδ : ε ≤ δ r s / 2 := by
    exact le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_univ (r, s)))
  have huδ : u ≤ δ r s := by
    nlinarith [hu, hεδ, hδpos r s]
  have hvδ : v ≤ δ r s := by
    nlinarith [hv, hεδ, hδpos r s]
  have hlocal :=
    (Classical.choose_spec (exists_intercluster_radius r s hrs)).2
  exact hlocal u v hu0 (by simpa [δ, hrs] using huδ)
    hv0 (by simpa [δ, hrs] using hvδ)

/-- Choose one uniform radius once and for all. -/
def epsilon : ℝ :=
  Classical.choose exists_uniform_intercluster_radius

@[simp] theorem epsilon_pos : 0 < epsilon :=
  (Classical.choose_spec exists_uniform_intercluster_radius).1

@[simp] theorem epsilon_le_quarter :
    epsilon ≤ (1 : ℝ) / 4 :=
  (Classical.choose_spec exists_uniform_intercluster_radius).2.1

/-- The four-cluster arrangement whose `i`-th member is the local family at the
base lollipop of its cluster, with parameter `t i`. -/
def clusterArrangement {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    (t : Fin n → ℝ) : Arrangement n :=
  fun i => PolynomialFamily.around (RationalBase.base (clusterOf q hq i)) (t i)

/-- Oriented strict code of one pair of the cluster arrangement. -/
def clusterPairCode {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    (t : Fin n → ℝ) (i j : Fin n) : StrictPairCode :=
  if clusterOf q hq i = clusterOf q hq j then
    if t i < t j then StrictPairCode.four else StrictPairCode.four.swap
  else interClusterCode (clusterOf q hq i) (clusterOf q hq j)

/-- A pair of the cluster arrangement realizes its code as soon as both
parameters lie in `(0, ε)` and they differ within a cluster. -/
theorem clusterArrangement_realizes {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    (t : Fin n → ℝ) {i j : Fin n}
    (hi : 0 < t i ∧ t i < epsilon) (hj : 0 < t j ∧ t j < epsilon)
    (hne : clusterOf q hq i = clusterOf q hq j → t i ≠ t j) :
    RealizesStrictPairCode (clusterPairCode q hq t i j)
      (clusterArrangement q hq t i) (clusterArrangement q hq t j) := by
  change RealizesStrictPairCode (clusterPairCode q hq t i j)
    (PolynomialFamily.around (RationalBase.base (clusterOf q hq i)) (t i))
    (PolynomialFamily.around (RationalBase.base (clusterOf q hq j)) (t j))
  unfold clusterPairCode
  by_cases hc : clusterOf q hq i = clusterOf q hq j
  · have hpne := hne hc
    by_cases hlt : t i < t j
    · rw [if_pos hc, if_pos hlt, ← hc]
      have hlocal := PolynomialFamily.local_realizes_four
        (le_of_lt hi.1) hlt (le_trans (le_of_lt hj.2) epsilon_le_quarter)
      have hmapped := (Lower.realizes_similarityTo_iff
        (RationalBase.base (clusterOf q hq i)) StrictPairCode.four _ _).2 hlocal
      simpa [PolynomialFamily.around] using hmapped
    · rw [if_pos hc, if_neg hlt, ← hc]
      have hrev : t j < t i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hpne)
      have hlocal := PolynomialFamily.local_realizes_four
        (le_of_lt hj.1) hrev (le_trans (le_of_lt hi.2) epsilon_le_quarter)
      have hmapped := (Lower.realizes_similarityTo_iff
        (RationalBase.base (clusterOf q hq i)) StrictPairCode.four _ _).2 hlocal
      exact (realizes_swap_iff StrictPairCode.four _ _).1
        (by simpa [PolynomialFamily.around] using hmapped)
  · rw [if_neg hc]
    exact (Classical.choose_spec exists_uniform_intercluster_radius).2.2
      (clusterOf q hq i) (clusterOf q hq j) hc (t i) (t j)
      (le_of_lt hi.1) (le_of_lt hi.2) (le_of_lt hj.1) (le_of_lt hj.2)

/-- The crossing number of a pair code is Karlsson's cluster table. -/
theorem clusterPairCode_crossings {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    (t : Fin n → ℝ) (i j : Fin n) :
    (((clusterPairCode q hq t i j).crossings : ℕ) : ℚ) =
      karlssonClusterPairCrossing (clusterOf q hq i) (clusterOf q hq j) := by
  unfold clusterPairCode
  by_cases hc : clusterOf q hq i = clusterOf q hq j
  · by_cases hlt : t i < t j
    · rw [if_pos hc, if_pos hlt, hc]; simp [karlssonClusterPairCrossing]
    · rw [if_pos hc, if_neg hlt, hc]; simp [karlssonClusterPairCrossing]
  · rw [if_neg hc]
    exact interClusterCode_crossings hc

/-- Parameters chosen for the first `m` indices: all in `(0, ε)`, distinct
within a cluster among the first `m`, and with no point on three of the first
`m` members. -/
def GoodPrefix {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    (m : ℕ) (t : Fin n → ℝ) : Prop :=
  (∀ i, 0 < t i ∧ t i < epsilon) ∧
  (∀ i j : Fin n, i ≠ j → i.val < m → j.val < m →
    clusterOf q hq i = clusterOf q hq j → t i ≠ t j) ∧
  (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → i.val < m → j.val < m → k.val < m →
    ∀ x, x ∈ (clusterArrangement q hq t i).carrier →
      x ∈ (clusterArrangement q hq t j).carrier →
      x ∉ (clusterArrangement q hq t k).carrier)

/-- One more parameter can always be chosen: each earlier pairwise intersection
point lies on only finitely many members of the new family. -/
theorem goodPrefix_succ {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n)
    {m : ℕ} (hm : m < n) {t : Fin n → ℝ} (ht : GoodPrefix q hq m t) :
    ∃ t' : Fin n → ℝ, GoodPrefix q hq (m + 1) t' := by
  classical
  obtain ⟨hbd, hdist, htri⟩ := ht
  let km : Fin n := ⟨m, hm⟩
  let A := clusterArrangement q hq t
  let earlier : Finset (Fin n) := Finset.univ.filter (fun j => j.val < m)
  let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1.val < m ∧ p.2.val < m ∧ p.1 ≠ p.2)
  let bad : Set ℝ :=
    (earlier.image t : Set ℝ) ∪
      ⋃ p ∈ pairs, ⋃ x ∈ pairCrossingSet (A p.1) (A p.2),
        {u | x ∈ (PolynomialFamily.around (RationalBase.base (clusterOf q hq km)) u).carrier}
  have hbad : bad.Finite := by
    refine (Finset.finite_toSet _).union ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) (fun p hp => ?_)
    simp only [pairs, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hp
    have hfin : (pairCrossingSet (A p.1) (A p.2)).Finite :=
      pairCrossingSet_finite_of_realizes
        (clusterArrangement_realizes q hq t (hbd p.1) (hbd p.2)
          (hdist p.1 p.2 hp.2.2 hp.1 hp.2.1))
    exact hfin.biUnion (fun x _ => PolynomialFamily.finite_around_through _ x)
  obtain ⟨u, ⟨hu0, hu1⟩, hubad⟩ :=
    ((Set.Ioo_infinite epsilon_pos).diff hbad).nonempty
  have hnear : ∀ j : Fin n, j.val < m → t j ≠ u := by
    intro j hj hju
    apply hubad
    left
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, by simp [earlier, hj], hju⟩)
  have hoff : ∀ i j : Fin n, i.val < m → j.val < m → i ≠ j →
      ∀ x, x ∈ (A i).carrier → x ∈ (A j).carrier →
        x ∉ (PolynomialFamily.around (RationalBase.base (clusterOf q hq km)) u).carrier := by
    intro i j hi hj hij x hxi hxj hxu
    apply hubad
    right
    simp only [Set.mem_iUnion]
    exact ⟨(i, j), by simp [pairs, hi, hj, hij], x, ⟨hxi, hxj⟩, hxu⟩
  refine ⟨Function.update t km u, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = km
    · subst hi; simp [hu0, hu1]
    · simp [Function.update_of_ne hi, hbd i]
  · intro i j hij hi hj hc
    by_cases hik : i = km
    · subst hik
      have hjk : j ≠ km := fun h => hij h.symm
      have hj' : j.val < m := by
        have : j.val ≠ m := fun h => hjk (Fin.ext h)
        omega
      simp only [Function.update_self, Function.update_of_ne hjk]
      exact fun h => hnear j hj' h.symm
    · by_cases hjk : j = km
      · subst hjk
        have hi' : i.val < m := by
          have : i.val ≠ m := fun h => hik (Fin.ext h)
          omega
        simp only [Function.update_self, Function.update_of_ne hik]
        exact hnear i hi'
      · have hi' : i.val < m := by
          have : i.val ≠ m := fun h => hik (Fin.ext h)
          omega
        have hj' : j.val < m := by
          have : j.val ≠ m := fun h => hjk (Fin.ext h)
          omega
        simp only [Function.update_of_ne hik, Function.update_of_ne hjk]
        exact hdist i j hij hi' hj' hc
  · -- members other than `km` are unchanged
    have hsame : ∀ i : Fin n, i ≠ km →
        clusterArrangement q hq (Function.update t km u) i = A i := by
      intro i hi
      simp [clusterArrangement, A, Function.update_of_ne hi]
    have hnew : clusterArrangement q hq (Function.update t km u) km =
        PolynomialFamily.around (RationalBase.base (clusterOf q hq km)) u := by
      simp [clusterArrangement]
    have hlt : ∀ i : Fin n, i ≠ km → i.val < m + 1 → i.val < m := by
      intro i hi hlt
      have : i.val ≠ m := fun h => hi (Fin.ext h)
      omega
    intro i j k hij hik hjk hi hj hk x hxi hxj hxk
    by_cases hik' : i = km
    · subst hik'
      rw [hnew] at hxi
      rw [hsame j (fun h => hij h.symm)] at hxj
      rw [hsame k (fun h => hik h.symm)] at hxk
      exact hoff j k (hlt j (fun h => hij h.symm) hj) (hlt k (fun h => hik h.symm) hk)
        hjk x hxj hxk hxi
    by_cases hjk' : j = km
    · subst hjk'
      rw [hnew] at hxj
      rw [hsame i hik'] at hxi
      rw [hsame k (fun h => hjk h.symm)] at hxk
      exact hoff i k (hlt i hik' hi) (hlt k (fun h => hjk h.symm) hk) hik x hxi hxk hxj
    by_cases hkk' : k = km
    · subst hkk'
      rw [hnew] at hxk
      rw [hsame i hik'] at hxi
      rw [hsame j hjk'] at hxj
      exact hoff i j (hlt i hik' hi) (hlt j hjk' hj) hij x hxi hxj hxk
    rw [hsame i hik'] at hxi
    rw [hsame j hjk'] at hxj
    rw [hsame k hkk'] at hxk
    exact htri i j k hij hik hjk (hlt i hik' hi) (hlt j hjk' hj) (hlt k hkk' hk)
      x hxi hxj hxk

/-- Parameters for all `n` members exist. -/
theorem exists_goodPrefix {n : ℕ} (q : QuadVec n) (hq : q ∈ quadVecs n) :
    ∀ m ≤ n, ∃ t : Fin n → ℝ, GoodPrefix q hq m t := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨fun _ => epsilon / 2, fun _ => ⟨half_pos epsilon_pos, by linarith [epsilon_pos]⟩,
        fun i _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun i _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
      intro hm
      obtain ⟨t, ht⟩ := ih (Nat.le_of_succ_le hm)
      exact goodPrefix_succ q hq hm ht

/-- The four-cluster blow-up: an arrangement with finite pairwise
intersections, no triple point, and the Karlsson crossing total. -/
theorem exists_generic_crossings_eq_lowerCrossingsOfQuad {n : ℕ}
    (q : QuadVec n) (hq : q ∈ quadVecs n) :
    ∃ A : Arrangement n,
      IsGeneric A ∧
      ((totalCrossingsNat A : ℕ) : ℚ) = lowerCrossingsOfQuad q := by
  obtain ⟨t, hbd, hdist, htri⟩ := exists_goodPrefix q hq n le_rfl
  let A := clusterArrangement q hq t
  have hreal : ∀ i j : Fin n, i ≠ j →
      RealizesStrictPairCode (clusterPairCode q hq t i j) (A i) (A j) :=
    fun i j hij => clusterArrangement_realizes q hq t (hbd i) (hbd j)
      (hdist i j hij i.isLt j.isLt)
  refine ⟨A, ⟨fun i j hij => pairCrossingSet_finite_of_realizes (hreal i j hij), ?_⟩, ?_⟩
  · intro i j k hij hik hjk
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hxi, hxj⟩, hxk⟩
    exact htri i j k hij hik hjk i.isLt j.isLt k.isLt x hxi hxj hxk
  · calc
      ((totalCrossingsNat A : ℕ) : ℚ) =
          clusteredKarlssonPairTableCrossings (clusterOf q hq) := by
        unfold totalCrossingsNat clusteredKarlssonPairTableCrossings pairSum
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp_lt : p.1 < p.2 := by
          rw [pairFinset, Finset.mem_filter] at hp
          exact hp.2
        rw [pairCrossingCount_eq_of_realizes (hreal p.1 p.2 (ne_of_lt hp_lt))]
        exact clusterPairCode_crossings q hq t p.1 p.2
      _ = karlssonClusterTableCrossingsOfQuad q :=
        (cardinalityClusteredKarlssonTableWitnessOfQuad q hq).pairSum_eq_table
      _ = lowerCrossingsOfQuad q :=
        karlssonClusterTableCrossingsOfQuad_eq_lowerCrossingsOfQuad q

/-- Exact region count for one admissible quadruple. -/
theorem exists_region_eq_lowerRegionsOfQuad {n : ℕ}
    (hregion : ∀ {m : ℕ} {A : Arrangement m}, IsGeneric A →
      regionCountRat A = ((totalCrossingsNat A : ℕ) : ℚ) + (m : ℚ) + 1)
    (q : QuadVec n) (hq : q ∈ quadVecs n) :
    ∃ A : Arrangement n,
      regionCountRat A = lowerRegionsOfQuad q := by
  rcases exists_generic_crossings_eq_lowerCrossingsOfQuad q hq with ⟨A, hgen, hcross⟩
  refine ⟨A, ?_⟩
  unfold lowerRegionsOfQuad
  rw [hregion hgen, hcross]

/-- Concrete lower realization in the algebraic interface. -/
theorem lowerRealization
    (hregion : ∀ {m : ℕ} {A : Arrangement m}, IsGeneric A →
      regionCountRat A = ((totalCrossingsNat A : ℕ) : ℚ) + (m : ℚ) + 1) (n : ℕ) :
    LowerRealization (Arrangement n) regionCountRat n := by
  intro q hq
  exact exists_region_eq_lowerRegionsOfQuad hregion q hq

end BlowUp
end Lower
end EndToEnd
end Concrete
end Lollipop

/-!
Manuscript Lemma 8.4 (`lem:blowup`): every admissible four-cluster size vector
has a generic realization with the Karlsson lower crossing polynomial.
-/

namespace Lollipop.Manuscript.Lemma_8_4

open Concrete Concrete.EndToEnd Concrete.EndToEnd.Lower

abbrev CoreStatement {n : Nat} (q : QuadVec n) : Prop :=
  q ∈ quadVecs n ->
    exists A : Arrangement n,
      IsGeneric A /\
      ((totalCrossingsNat A : Nat) : Rat) = lowerCrossingsOfQuad q

end Lollipop.Manuscript.Lemma_8_4

namespace Lollipop.Manuscript.Lemma_8_4

open Concrete Concrete.EndToEnd Concrete.EndToEnd.Lower

theorem proof {n : Nat} (q : QuadVec n) : CoreStatement q := by
  intro hq
  exact BlowUp.exists_generic_crossings_eq_lowerCrossingsOfQuad q hq

end Lollipop.Manuscript.Lemma_8_4
