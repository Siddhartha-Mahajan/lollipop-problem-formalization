import Lollipop.Lemma_5_1.Proof
import Lollipop.Theorem_4_1.Proof
import Lollipop.Theorem_7_1.Proof
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Euclidean lollipops

This file starts the certificate-free endpoint requested in
`audit/UNCONDITIONAL_FORMALIZATION_VERDICT.md`.

The older public theorem proves the manuscript formula from abstract geometry
certificates.  Here the geometric object is concrete: a lollipop in the
Euclidean plane is a circle together with the outward radial stem determined by
a single nonzero vector.  Regions are actual connected components of the
complement.

The hard upper and lower geometric theorems are not assumed here.  They are
named as concrete propositions, and `lollipopMaximum_of_upper_lower` records
the final assembly step those proofs must feed.
-/

noncomputable section

namespace Lollipop
namespace Concrete

open Set

/-- The Euclidean plane used for the certificate-free lollipop model. -/
abbrev Point : Type :=
  EuclideanSpace ℝ (Fin 2)

/--
A concrete lollipop is determined by a center and one nonzero radial vector.
The circle has radius `‖radial‖`, and the stem starts at `center + radial` and
continues in the same outward radial direction.
-/
structure Lollipop where
  center : Point
  radial : Point
  radial_ne_zero : radial ≠ 0

namespace Lollipop

@[ext] theorem ext {L M : Lollipop}
    (hcenter : L.center = M.center) (hradial : L.radial = M.radial) :
    L = M := by
  cases L
  cases M
  simp_all

/-- The circle radius determined by the radial vector. -/
def radius (L : Lollipop) : ℝ :=
  ‖L.radial‖

/-- The point where the stem attaches to the circle. -/
def anchor (L : Lollipop) : Point :=
  L.center + L.radial

/-- The circular primitive of a lollipop. -/
def circle (L : Lollipop) : Set Point :=
  {x | ‖x - L.center‖ = L.radius}

/-- The outward radial stem of a lollipop. -/
def stem (L : Lollipop) : Set Point :=
  {x | ∃ t : ℝ, 1 ≤ t ∧ x = L.center + t • L.radial}

/-- The full carrier: circle plus outward radial stem. -/
def carrier (L : Lollipop) : Set Point :=
  L.circle ∪ L.stem

theorem radius_pos (L : Lollipop) : 0 < L.radius := by
  simpa [radius, norm_pos_iff] using L.radial_ne_zero

theorem radius_ne_zero (L : Lollipop) : L.radius ≠ 0 :=
  ne_of_gt (radius_pos L)

theorem anchor_mem_circle (L : Lollipop) : L.anchor ∈ L.circle := by
  simp [circle, anchor, radius]

theorem anchor_mem_stem (L : Lollipop) : L.anchor ∈ L.stem := by
  refine ⟨1, le_rfl, ?_⟩
  simp [anchor]

theorem circle_subset_carrier (L : Lollipop) : L.circle ⊆ L.carrier :=
  fun _ hx => Or.inl hx

end Lollipop

/-- An arrangement of `n` concrete lollipops. -/
abbrev Arrangement (n : ℕ) : Type :=
  Fin n → Lollipop

/-- The occupied carrier set of an arrangement. -/
def occupied {n : ℕ} (A : Arrangement n) : Set Point :=
  ⋃ i, (A i).carrier

theorem mem_occupied_iff {n : ℕ} {A : Arrangement n} {x : Point} :
    x ∈ occupied A ↔ ∃ i : Fin n, x ∈ (A i).carrier := by
  simp [occupied]

/-- The complement of the occupied set, as a topological subtype. -/
abbrev FreeSpace {n : ℕ} (A : Arrangement n) : Type :=
  {x : Point // x ∉ occupied A}

/--
The number of connected components of the complement.

This uses `Nat.card`, so it is zero if the connected-component type has not
yet been proved finite.  A complete formalization must separately prove
finiteness for finite lollipop arrangements and then connect this definition
to the planar graph/topology engine.
-/
def regionCount {n : ℕ} (A : Arrangement n) : ℕ :=
  Nat.card (ConnectedComponents (FreeSpace A))

/-- Region count coerced to `ℚ`, matching the manuscript formula stack. -/
def regionCountRat {n : ℕ} (A : Arrangement n) : ℚ :=
  regionCount A

/-- The displayed manuscript candidate value. -/
def candidate (n : ℕ) : ℚ :=
  4 * ((n.choose 2 : ℕ) : ℚ) +
    TheoremOneManuscript.manuscriptS n + (n : ℚ) + 1

/-- Concrete upper-bound statement for the certificate-free endpoint. -/
def RegionUpperStatement (n : ℕ) : Prop :=
  ∀ A : Arrangement n, regionCountRat A ≤ candidate n

/-- Concrete lower-bound statement for the certificate-free endpoint. -/
def RegionLowerStatement (n : ℕ) : Prop :=
  ∃ A : Arrangement n, regionCountRat A = candidate n

/-- The intended certificate-free maximum theorem statement. -/
def LollipopMaximumStatement (n : ℕ) : Prop :=
  IsGreatest (Set.range (fun A : Arrangement n => regionCountRat A)) (candidate n)

/--
The final assembly step for the concrete endpoint.

The remaining work is to prove `RegionUpperStatement n` and
`RegionLowerStatement n` from the actual Euclidean geometry/topology.  Once
those are available, this theorem produces the desired `IsGreatest` statement
without any `GeometryCertificates` argument.
-/
theorem lollipopMaximum_of_upper_lower {n : ℕ}
    (hupper : RegionUpperStatement n)
    (hlower : RegionLowerStatement n) :
    LollipopMaximumStatement n := by
  constructor
  · rcases hlower with ⟨A, hA⟩
    exact ⟨A, hA⟩
  · intro y hy
    rcases hy with ⟨A, rfl⟩
    exact hupper A

end Concrete
end Lollipop

/-!
# Elementary topology of concrete lollipops

This file proves the first concrete topological facts needed by the
certificate-free endpoint: the primitive circle and stem are closed and
connected, and therefore the full lollipop carrier is closed and connected.
-/

noncomputable section

namespace Lollipop
namespace Concrete

open Set

namespace Lollipop

/-- The concrete point space is genuinely two-dimensional. -/
theorem one_lt_rank_point : 1 < Module.rank ℝ Point := by
  have hrank :
      Module.rank ℝ Point = Module.rank ℝ (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toLinearEquiv.rank_eq
  rw [hrank, rank_fin_fun]
  norm_num

/-- The affine parametrization of the outward stem. -/
def stemMap (L : Lollipop) (t : ℝ) : Point :=
  L.center + t • L.radial

theorem continuous_stemMap (L : Lollipop) : Continuous (stemMap L) := by
  unfold stemMap
  fun_prop

/-- The concrete circle is the usual metric sphere. -/
theorem circle_eq_sphere (L : Lollipop) :
    L.circle = Metric.sphere L.center L.radius := by
  ext x
  simp [circle]

theorem isClosed_circle (L : Lollipop) : IsClosed L.circle := by
  rw [circle_eq_sphere]
  exact Metric.isClosed_sphere

theorem isConnected_circle (L : Lollipop) : IsConnected L.circle := by
  rw [circle_eq_sphere]
  exact isConnected_sphere one_lt_rank_point L.center
    (le_of_lt (radius_pos L))

/-- The stem is the image of the closed ray `[1, ∞)` under its affine map. -/
theorem stem_eq_image_Ici (L : Lollipop) :
    L.stem = stemMap L '' Ici (1 : ℝ) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

theorem isClosed_stem (L : Lollipop) : IsClosed L.stem := by
  rw [stem_eq_image_Ici]
  have hsmul : IsClosed ((fun t : ℝ => t • L.radial) '' Ici (1 : ℝ)) :=
    (isClosedEmbedding_smul_left (𝕜 := ℝ) L.radial_ne_zero).isClosedMap
      (Ici (1 : ℝ)) isClosed_Ici
  have htranslate :
      IsClosed ((fun y : Point => L.center + y) ''
        ((fun t : ℝ => t • L.radial) '' Ici (1 : ℝ))) :=
    (Homeomorph.addLeft L.center).isClosedMap
      ((fun t : ℝ => t • L.radial) '' Ici (1 : ℝ)) hsmul
  convert htranslate using 1
  ext x
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨t • L.radial, ⟨t, ht, rfl⟩, by simpa [stemMap] using htx⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, htx⟩
    exact ⟨t, ht, by simpa [stemMap] using htx⟩

theorem isConnected_stem (L : Lollipop) : IsConnected L.stem := by
  rw [stem_eq_image_Ici]
  exact isConnected_Ici.image (stemMap L) (continuous_stemMap L).continuousOn

theorem isClosed_carrier (L : Lollipop) : IsClosed L.carrier := by
  simpa [carrier] using (isClosed_circle L).union (isClosed_stem L)

theorem isConnected_carrier (L : Lollipop) : IsConnected L.carrier := by
  have hmeet : (L.circle ∩ L.stem).Nonempty :=
    ⟨L.anchor, anchor_mem_circle L, anchor_mem_stem L⟩
  simpa [carrier] using
    (isConnected_circle L).union hmeet (isConnected_stem L)

/-- Actual unit stem direction. -/
def unitRadial (L : Lollipop) : Point := L.radius⁻¹ • L.radial

@[simp] theorem norm_unitRadial (L : Lollipop) : ‖L.unitRadial‖ = 1 := by
  rw [unitRadial, norm_smul, Real.norm_eq_abs]
  rw [abs_inv]
  rw [abs_of_pos L.radius_pos]
  exact inv_mul_cancel₀ L.radius_ne_zero

theorem unitRadial_ne_zero (L : Lollipop) : L.unitRadial ≠ 0 := by
  intro h
  have hnorm := L.norm_unitRadial
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

theorem radial_eq_radius_smul_unitRadial (L : Lollipop) :
    L.radial = L.radius • L.unitRadial := by
  simp [unitRadial, smul_smul, L.radius_ne_zero]

/-- Unit-speed form of the stem. -/
def stemByDistance (L : Lollipop) : Set Point :=
  {x | ∃ q : ℝ, L.radius ≤ q ∧ x = L.center + q • L.unitRadial}

@[simp] theorem stem_eq_stemByDistance (L : Lollipop) :
    L.stem = L.stemByDistance := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * L.radius, by nlinarith [L.radius_pos], ?_⟩
    rw [L.radial_eq_radius_smul_unitRadial, smul_smul]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q / L.radius, (le_div_iff₀ L.radius_pos).2 (by simpa using hq), ?_⟩
    rw [L.radial_eq_radius_smul_unitRadial, smul_smul]
    field_simp [L.radius_ne_zero]

end Lollipop

end Concrete
end Lollipop

/-!
# Empty concrete arrangement

The obstruction note points out that the abstract certificate interface can
misrepresent the `n = 0` case.  In the concrete Euclidean model, the empty
arrangement has the whole plane as free space, hence exactly one connected
component.
-/

noncomputable section

namespace Lollipop
namespace Concrete

open Set

theorem occupied_zero (A : Arrangement 0) : occupied A = ∅ := by
  ext x
  simp [occupied]

theorem freeSpace_zero_nonempty (A : Arrangement 0) : Nonempty (FreeSpace A) :=
  ⟨⟨0, by simp [occupied_zero A]⟩⟩

/-- The empty arrangement has exactly one complementary region. -/
theorem regionCount_zero (A : Arrangement 0) : regionCount A = 1 := by
  have hset : {x : Point | x ∉ occupied A} = univ := by
    ext x
    simp [occupied_zero A]
  have hpre : IsPreconnected ({x : Point | x ∉ occupied A}) := by
    rw [hset]
    exact isPreconnected_univ
  haveI : PreconnectedSpace (FreeSpace A) := Subtype.preconnectedSpace hpre
  have hsub : Subsingleton (ConnectedComponents (FreeSpace A)) := inferInstance
  have hnon : Nonempty (ConnectedComponents (FreeSpace A)) :=
    ConnectedComponents.nonempty_iff_nonempty.mpr (freeSpace_zero_nonempty A)
  unfold regionCount
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hnon⟩

theorem regionCountRat_zero (A : Arrangement 0) : regionCountRat A = 1 := by
  simp [regionCountRat, regionCount_zero A]

end Concrete
end Lollipop

/-!
Geometric-input reduction.

This module moves the remaining upper-bound boundary one step closer to the
manuscript.  Instead of asking for a prebuilt colored graph certificate, it
starts from the geometric predicates used in the paper: `close` and
`intriguing`, a pairwise crossing table, the pointwise geometric crossing
bounds, and the two finite forbidden-pair facts.  Lean then constructs the
four-colored graph and produces the colored-graph upper certificate used by
the fully internalized colored Turan stack.
-/

namespace Lollipop
namespace TheoremOneEndToEnd

open BigOperators

universe u

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ColoredGraph

variable {V : Type u} [DecidableEq V]

/-- The four-coloring determined by the manuscript's two geometric predicates.
Color `B` means `D`-only, i.e. not close but intriguing; color `A` means
`E`-only, i.e. close but not intriguing; color `X` means neither close nor
intriguing. -/
def colorOfCloseIntriguing
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (v w : V) : PairColor :=
  if v = w then
    PairColor.zero
  else if close v w then
    if intriguing v w then PairColor.zero else PairColor.A
  else if intriguing v w then
    PairColor.B
  else
    PairColor.X

/-- The colored graph built from the close/intriguing predicates. -/
def ofCloseIntriguing
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v) :
    ColoredGraph V where
  color := colorOfCloseIntriguing close intriguing
  color_symm := by
    intro v w
    by_cases hvw : v = w
    · subst w
      simp [colorOfCloseIntriguing]
    · have hwv : w ≠ v := Ne.symm hvw
      simp [colorOfCloseIntriguing, hvw, hwv,
        hclose_symm v w, hintr_symm v w]
  color_self := by
    intro v
    simp [colorOfCloseIntriguing]

@[simp]
theorem ofCloseIntriguing_color
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v)
    (v w : V) :
    (ofCloseIntriguing close intriguing hclose_symm hintr_symm).color v w =
      colorOfCloseIntriguing close intriguing v w := by
  rfl

/-- In the close/intriguing coloring, the derived `D` graph is exactly the
off-diagonal relation "not close". -/
theorem ofCloseIntriguing_DGraph_adj_iff
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v)
    {v w : V} :
    (ofCloseIntriguing close intriguing hclose_symm hintr_symm).DGraph.Adj v w ↔
      v ≠ w ∧ ¬ close v w := by
  by_cases hvw : v = w
  · subst w
    simp [DGraph, colorOfCloseIntriguing, isDColor]
  · by_cases hc : close v w <;>
      by_cases hi : intriguing v w <;>
        simp [DGraph, colorOfCloseIntriguing, isDColor, hvw, hc, hi]

/-- In the close/intriguing coloring, the derived `E` graph is exactly the
off-diagonal relation "not intriguing". -/
theorem ofCloseIntriguing_EGraph_adj_iff
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v)
    {v w : V} :
    (ofCloseIntriguing close intriguing hclose_symm hintr_symm).EGraph.Adj v w ↔
      v ≠ w ∧ ¬ intriguing v w := by
  by_cases hvw : v = w
  · subst w
    simp [EGraph, colorOfCloseIntriguing, isEColor]
  · by_cases hc : close v w <;>
      by_cases hi : intriguing v w <;>
        simp [EGraph, colorOfCloseIntriguing, isEColor, hvw, hc, hi]

/-- If every four vertices contain a close pair, the `D = not close` graph is
`K_4`-free. -/
theorem ofCloseIntriguing_DGraph_cliqueFree_four
    [Fintype V]
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v)
    (hclose_four :
      ∀ t : Finset V, t.card = 4 →
        ∃ v ∈ t, ∃ w ∈ t, v ≠ w ∧ close v w) :
    (ofCloseIntriguing close intriguing hclose_symm hintr_symm).DGraph.CliqueFree 4 := by
  intro t ht
  rcases hclose_four t ht.card_eq with ⟨v, hv, w, hw, hvw, hclose⟩
  have hadj := ht.isClique hv hw hvw
  have hnot_close :
      ¬ close v w := by
    exact ((ofCloseIntriguing_DGraph_adj_iff
      close intriguing hclose_symm hintr_symm).mp hadj).2
  exact hnot_close hclose

/-- If every five vertices contain an intriguing pair, the `E = not
intriguing` graph is `K_5`-free. -/
theorem ofCloseIntriguing_EGraph_cliqueFree_five
    [Fintype V]
    (close intriguing : V → V → Prop)
    [DecidableRel close] [DecidableRel intriguing]
    (hclose_symm : ∀ v w : V, close v w ↔ close w v)
    (hintr_symm : ∀ v w : V, intriguing v w ↔ intriguing w v)
    (hintr_five :
      ∀ t : Finset V, t.card = 5 →
        ∃ v ∈ t, ∃ w ∈ t, v ≠ w ∧ intriguing v w) :
    (ofCloseIntriguing close intriguing hclose_symm hintr_symm).EGraph.CliqueFree 5 := by
  intro t ht
  rcases hintr_five t ht.card_eq with ⟨v, hv, w, hw, hvw, hintr⟩
  have hadj := ht.isClique hv hw hvw
  have hnot_intr :
      ¬ intriguing v w := by
    exact ((ofCloseIntriguing_EGraph_adj_iff
      close intriguing hclose_symm hintr_symm).mp hadj).2
  exact hnot_intr hintr

end ColoredGraph

section PairSums

/-- For a symmetric zero-diagonal table on `Fin n`, the ordered double sum is
twice the increasing-pair sum. -/
theorem two_pairSum_eq_double_sum_of_symm_zero_diag
    (n : Nat) (f : Fin n → Fin n → Rat)
    (hsymm : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
    2 * pairSum n f = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  classical
  let all : Finset (Fin n × Fin n) := Finset.univ
  let ltSet : Finset (Fin n × Fin n) := all.filter (fun p => p.1 < p.2)
  let gtSet : Finset (Fin n × Fin n) := all.filter (fun p => p.2 < p.1)
  let eqSet : Finset (Fin n × Fin n) := all.filter (fun p => p.1 = p.2)
  have hpair : pairFinset n = ltSet := by
    ext p
    simp [pairFinset, ltSet, all]
  have hgt_eq :
      (∑ p ∈ gtSet, f p.1 p.2) =
        ∑ p ∈ ltSet, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp [gtSet, ltSet, all] at hp ⊢
      exact hp
    · intro a ha b hb h
      cases a
      cases b
      simp at h
      aesop
    · intro b hb
      refine ⟨(b.2, b.1), ?_, ?_⟩
      · simp [gtSet, ltSet, all] at hb ⊢
        exact hb
      · simp
    · intro p hp
      exact hsymm p.1 p.2
  have heq_zero : (∑ p ∈ eqSet, f p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp [eqSet, all] at hp
    simpa [hp] using hdiag p.1
  have hpartition : all = ltSet ∪ eqSet ∪ gtSet := by
    ext p
    simp [all, ltSet, eqSet, gtSet]
    omega
  have hdisj_lt_eq : Disjoint ltSet eqSet := by
    rw [Finset.disjoint_left]
    intro p hlt heq
    simp [ltSet, eqSet, all] at hlt heq
    omega
  have hdisj_lteq_gt : Disjoint (ltSet ∪ eqSet) gtSet := by
    rw [Finset.disjoint_left]
    intro p hp hgt
    rw [Finset.mem_union] at hp
    simp [ltSet, eqSet, gtSet, all] at hp hgt
    rcases hp with hp | hp <;> omega
  have hfull_parts :
      (∑ p : Fin n × Fin n, f p.1 p.2) =
        (∑ p ∈ ltSet, f p.1 p.2) +
        (∑ p ∈ eqSet, f p.1 p.2) +
        (∑ p ∈ gtSet, f p.1 p.2) := by
    calc
      (∑ p : Fin n × Fin n, f p.1 p.2) =
          ∑ p ∈ all, f p.1 p.2 := by
            simp [all]
      _ = ∑ p ∈ ltSet ∪ eqSet ∪ gtSet, f p.1 p.2 := by
            rw [← hpartition]
      _ = (∑ p ∈ ltSet ∪ eqSet, f p.1 p.2) +
            (∑ p ∈ gtSet, f p.1 p.2) := by
            rw [Finset.sum_union hdisj_lteq_gt]
      _ = ((∑ p ∈ ltSet, f p.1 p.2) +
            (∑ p ∈ eqSet, f p.1 p.2)) +
            (∑ p ∈ gtSet, f p.1 p.2) := by
            rw [Finset.sum_union hdisj_lt_eq]
      _ = (∑ p ∈ ltSet, f p.1 p.2) +
            (∑ p ∈ eqSet, f p.1 p.2) +
            (∑ p ∈ gtSet, f p.1 p.2) := by
            ring
  have hprod :
      (∑ i : Fin n, ∑ j : Fin n, f i j) =
        ∑ p : Fin n × Fin n, f p.1 p.2 := by
    symm
    rw [← Finset.sum_product
      (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (fun p : Fin n × Fin n => f p.1 p.2)]
    simp only [Finset.univ_product_univ]
  rw [hprod, hfull_parts, heq_zero, hgt_eq]
  unfold pairSum
  rw [hpair]
  ring

/-- A colored graph on `Fin n` has ordered objective equal to twice the
increasing-pair color-weight sum. -/
theorem two_pairSum_colorWeight_eq_orderedColorWeight
    (n : Nat) (C : ColoredGraph (Fin n)) :
    2 * pairSum n (fun i j => (C.color i j).weight) =
      C.orderedColorWeight := by
  rw [two_pairSum_eq_double_sum_of_symm_zero_diag]
  · rfl
  · intro i j
    rw [C.color_symm i j]
  · intro i
    simp [C.color_self i, PairColor.weight]

end PairSums

/-- The exact geometric data from which Lean can build the current strongest
upper certificate: close/intriguing relations, pairwise crossings, the
pointwise geometric crossing bounds, and the two forbidden-pair facts. -/
structure PairwiseGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  close : Fin nNat → Fin nNat → Prop
  intriguing : Fin nNat → Fin nNat → Prop
  [close_decidable : DecidableRel close]
  [intriguing_decidable : DecidableRel intriguing]
  close_symm : ∀ i j : Fin nNat, close i j ↔ close j i
  intriguing_symm : ∀ i j : Fin nNat, intriguing i j ↔ intriguing j i
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close : ∀ i j : Fin nNat, i < j → close i j → cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j → intriguing i j → cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j → close i j → intriguing i j → cross i j ≤ 4
  close_pair_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ close i j
  intriguing_pair_in_every_five :
    ∀ t : Finset (Fin nNat), t.card = 5 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ intriguing i j
  regions_eq : regions = crossings + (nNat : Rat) + 1

namespace PairwiseGeometricLollipopUpper

/-- The colored graph canonically associated to the geometric predicates. -/
noncomputable def coloredGraph (L : PairwiseGeometricLollipopUpper) :
    ColoredGraph (Fin L.nNat) := by
  letI : DecidableRel L.close := L.close_decidable
  letI : DecidableRel L.intriguing := L.intriguing_decidable
  exact ColoredGraph.ofCloseIntriguing
    L.close L.intriguing L.close_symm L.intriguing_symm

/-- Its pair score is exactly the color weight of the associated pair. -/
noncomputable def score (L : PairwiseGeometricLollipopUpper) :
    Fin L.nNat → Fin L.nNat → Rat :=
  fun i j => ((L.coloredGraph).color i j).weight

/-- The pointwise geometric cases imply the manuscript's
`cross <= 4 + score` estimate. -/
theorem pointwise_crossing_bound
    (L : PairwiseGeometricLollipopUpper) :
    ∀ i j : Fin L.nNat, i < j → L.cross i j ≤ 4 + L.score i j := by
  intro i j hij
  letI : DecidableRel L.close := L.close_decidable
  letI : DecidableRel L.intriguing := L.intriguing_decidable
  have hne : i ≠ j := ne_of_lt hij
  by_cases hc : L.close i j
  · by_cases hi : L.intriguing i j
    · have hcross := L.cross_le_close_intriguing i j hij hc hi
      simp [score, coloredGraph, ColoredGraph.colorOfCloseIntriguing,
        hne, hc, hi, PairColor.weight] at hcross ⊢
      linarith
    · have hcross := L.cross_le_close i j hij hc
      simp [score, coloredGraph, ColoredGraph.colorOfCloseIntriguing,
        hne, hc, hi, PairColor.weight] at hcross ⊢
      linarith
  · by_cases hi : L.intriguing i j
    · have hcross := L.cross_le_intriguing i j hij hi
      simp [score, coloredGraph, ColoredGraph.colorOfCloseIntriguing,
        hne, hc, hi, PairColor.weight] at hcross ⊢
      linarith
    · have hcross := L.cross_le_general i j hij
      simp [score, coloredGraph, ColoredGraph.colorOfCloseIntriguing,
        hne, hc, hi, PairColor.weight] at hcross ⊢
      linarith

/-- Convert geometric close/intriguing data into the colored-graph certificate
used by the internalized colored Turan proof. -/
noncomputable def toPairwiseColoredGraphCertifiedLollipopUpper
    (L : PairwiseGeometricLollipopUpper) :
    PairwiseColoredGraphCertifiedLollipopUpper where
  nNat := L.nNat
  crossings := L.crossings
  regions := L.regions
  cross := L.cross
  score := L.score
  pair :=
    { nNat := L.nNat
      sigma := pairSum L.nNat L.score
      Vertex := Fin L.nNat
      C := L.coloredGraph
      D_cliqueFree := by
        letI : DecidableRel L.close := L.close_decidable
        letI : DecidableRel L.intriguing := L.intriguing_decidable
        simpa [coloredGraph] using
          ColoredGraph.ofCloseIntriguing_DGraph_cliqueFree_four
            L.close L.intriguing L.close_symm L.intriguing_symm
            L.close_pair_in_every_four
      E_cliqueFree := by
        letI : DecidableRel L.close := L.close_decidable
        letI : DecidableRel L.intriguing := L.intriguing_decidable
        simpa [coloredGraph] using
          ColoredGraph.ofCloseIntriguing_EGraph_cliqueFree_five
            L.close L.intriguing L.close_symm L.intriguing_symm
            L.intriguing_pair_in_every_five
      card_eq := Fintype.card_fin L.nNat
      sigma_le_color := by
        have hordered :=
          two_pairSum_colorWeight_eq_orderedColorWeight L.nNat L.coloredGraph
        change
          pairSum L.nNat (fun i j => (L.coloredGraph.color i j).weight) ≤
            L.coloredGraph.orderedColorWeight / 2
        linarith }
  pair_nNat := rfl
  crossings_le_pairSum := L.crossings_le_pairSum
  pointwise_crossing_bound := L.pointwise_crossing_bound
  score_sum_le_sigma := by rfl
  regions_eq := L.regions_eq

end PairwiseGeometricLollipopUpper

end TheoremOneEndToEnd
end Lollipop

/-!
Finite direction pigeonhole for the close-pair input.

The manuscript uses the elementary fact that among four stem directions in the
plane, two differ by at most a right angle.  This file formalizes the
one-dimensional normalized-angle core of that fact: for four numbers in
cyclic order in `[0, 1)`, one adjacent cyclic gap is at most `1 / 4`.
-/

namespace Lollipop
namespace TheoremOneEndToEnd
namespace CloseDirection

/-- Two normalized directions are close when their circular distance on
`R/Z` is at most `1 / 4`. -/
def cyclicClosePair (a b : ℝ) : Prop :=
  |a - b| ≤ (1 / 4 : ℝ) ∨ (3 / 4 : ℝ) ≤ |a - b|

/-- The canonical close relation from a normalized direction map. -/
def cyclicClose {V : Type*} (theta : V → ℝ) (i j : V) : Prop :=
  cyclicClosePair (theta i) (theta j)

theorem cyclicClosePair_symm (a b : ℝ) :
    cyclicClosePair a b ↔ cyclicClosePair b a := by
  unfold cyclicClosePair
  rw [abs_sub_comm a b]

theorem cyclicClose_symm {V : Type*} (theta : V → ℝ) (i j : V) :
    cyclicClose theta i j ↔ cyclicClose theta j i := by
  exact cyclicClosePair_symm (theta i) (theta j)

private theorem cyclicClosePair_of_ordered_sub_le
    {a b : ℝ} (hab : a ≤ b) (h : b - a ≤ (1 / 4 : ℝ)) :
    cyclicClosePair a b := by
  left
  have habs : |a - b| = b - a := by
    rw [abs_of_nonpos]
    · ring
    · linarith
  rwa [habs]

private theorem cyclicClosePair_of_wrap_gap_le
    {a b : ℝ} (_hab : a ≤ b) (h : a + 1 - b ≤ (1 / 4 : ℝ)) :
    cyclicClosePair b a := by
  right
  have habs : |b - a| = b - a := by
    rw [abs_of_nonneg]
    linarith
  rw [habs]
  linarith

/-- Four normalized directions in cyclic order contain a close adjacent pair. -/
theorem sorted_four_has_cyclicClose
    (theta : Fin 4 → ℝ)
    (h0 : 0 ≤ theta 0)
    (h01 : theta 0 ≤ theta 1)
    (h12 : theta 1 ≤ theta 2)
    (h23 : theta 2 ≤ theta 3)
    (h3 : theta 3 < 1) :
    ∃ i : Fin 4, ∃ j : Fin 4, i ≠ j ∧ cyclicClose theta i j := by
  by_cases h01gap : theta 1 - theta 0 ≤ (1 / 4 : ℝ)
  · exact ⟨0, 1, by decide,
      cyclicClosePair_of_ordered_sub_le h01 h01gap⟩
  · by_cases h12gap : theta 2 - theta 1 ≤ (1 / 4 : ℝ)
    · exact ⟨1, 2, by decide,
        cyclicClosePair_of_ordered_sub_le h12 h12gap⟩
    · by_cases h23gap : theta 3 - theta 2 ≤ (1 / 4 : ℝ)
      · exact ⟨2, 3, by decide,
          cyclicClosePair_of_ordered_sub_le h23 h23gap⟩
      · by_cases hwrap : theta 0 + 1 - theta 3 ≤ (1 / 4 : ℝ)
        · have h03 : theta 0 ≤ theta 3 := by linarith
          exact ⟨3, 0, by decide,
            cyclicClosePair_of_wrap_gap_le h03 hwrap⟩
        · have h01gt : (1 / 4 : ℝ) < theta 1 - theta 0 :=
            lt_of_not_ge h01gap
          have h12gt : (1 / 4 : ℝ) < theta 2 - theta 1 :=
            lt_of_not_ge h12gap
          have h23gt : (1 / 4 : ℝ) < theta 3 - theta 2 :=
            lt_of_not_ge h23gap
          have hwrapgt : (1 / 4 : ℝ) < theta 0 + 1 - theta 3 :=
            lt_of_not_ge hwrap
          nlinarith

/-- Cyclic ordering data for a four-element subset.  The enumeration lists the
four directions in nondecreasing normalized-angle order. -/
structure FourSetCyclicOrderData {V : Type*} (theta : V → ℝ)
    (t : Finset V) where
  enumerate : Fin 4 ≃ {x : V // x ∈ t}
  sorted01 : theta (enumerate 0) ≤ theta (enumerate 1)
  sorted12 : theta (enumerate 1) ≤ theta (enumerate 2)
  sorted23 : theta (enumerate 2) ≤ theta (enumerate 3)

namespace FourSetCyclicOrderData

/-- Ordered direction data on a four-set yields a close pair in that four-set. -/
theorem exists_cyclicClose_pair
    {V : Type*} {theta : V → ℝ} {t : Finset V}
    (D : FourSetCyclicOrderData theta t)
    (htheta_nonneg : ∀ x ∈ t, 0 ≤ theta x)
    (htheta_lt_one : ∀ x ∈ t, theta x < 1) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ cyclicClose theta x y := by
  let localTheta : Fin 4 → ℝ := fun i => theta (D.enumerate i)
  have h0 : 0 ≤ localTheta 0 :=
    htheta_nonneg (D.enumerate 0) (D.enumerate 0).property
  have h3 : localTheta 3 < 1 :=
    htheta_lt_one (D.enumerate 3) (D.enumerate 3).property
  rcases sorted_four_has_cyclicClose localTheta h0
      D.sorted01 D.sorted12 D.sorted23 h3 with
    ⟨i, j, hij, hclose⟩
  refine ⟨D.enumerate i, (D.enumerate i).property,
    D.enumerate j, (D.enumerate j).property, ?_, hclose⟩
  intro hval
  exact hij (D.enumerate.injective (Subtype.ext hval))

end FourSetCyclicOrderData

/-- Any four normalized directions contain a close pair.  This packages the
sorting step with mathlib's `List.mergeSort`, so later geometric certificates
only need a normalized direction map rather than sorted order data for every
four-subset. -/
theorem exists_cyclicClose_pair_of_card_four
    {V : Type*} [DecidableEq V]
    (theta : V → ℝ) {t : Finset V} (ht : t.card = 4)
    (htheta_nonneg : ∀ x ∈ t, 0 ≤ theta x)
    (htheta_lt_one : ∀ x ∈ t, theta x < 1) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ cyclicClose theta x y := by
  classical
  let r : V → V → Prop := fun x y => theta x ≤ theta y
  letI : IsTrans V r :=
    ⟨fun _x _y _z hxy hyz => le_trans hxy hyz⟩
  letI : Std.Total r :=
    ⟨fun x y => le_total (theta x) (theta y)⟩
  let l : List V := t.toList.mergeSort (fun x y => theta x ≤ theta y)
  have hperm : List.Perm l t.toList := by
    simpa [l] using List.mergeSort_perm t.toList (fun x y => theta x ≤ theta y)
  have hlen : l.length = 4 := by
    simp [l, Finset.length_toList, ht]
  have hsorted : l.Pairwise r := by
    simpa [l, r] using List.pairwise_mergeSort' r t.toList
  have hnodup : l.Nodup := by
    simpa [l] using
      (Finset.nodup_toList t).mergeSort
        (le := fun x y => theta x ≤ theta y)
  let idx : Fin 4 → Fin l.length := fun i => Fin.cast hlen.symm i
  let localTheta : Fin 4 → ℝ := fun i => theta (l.get (idx i))
  have hmem : ∀ i : Fin 4, l.get (idx i) ∈ t := by
    intro i
    have hmem_l : l.get (idx i) ∈ l := List.get_mem l (idx i)
    have hmem_toList : l.get (idx i) ∈ t.toList :=
      hperm.mem_iff.mp hmem_l
    simpa using hmem_toList
  have h0 : 0 ≤ localTheta 0 :=
    htheta_nonneg (l.get (idx 0)) (hmem 0)
  have h3 : localTheta 3 < 1 :=
    htheta_lt_one (l.get (idx 3)) (hmem 3)
  have h01 : localTheta 0 ≤ localTheta 1 := by
    exact hsorted.rel_get_of_lt (show idx 0 < idx 1 by
      rw [Fin.lt_def]
      norm_num [idx])
  have h12 : localTheta 1 ≤ localTheta 2 := by
    exact hsorted.rel_get_of_lt (show idx 1 < idx 2 by
      rw [Fin.lt_def]
      norm_num [idx])
  have h23 : localTheta 2 ≤ localTheta 3 := by
    exact hsorted.rel_get_of_lt (show idx 2 < idx 3 by
      rw [Fin.lt_def]
      norm_num [idx])
  rcases sorted_four_has_cyclicClose localTheta h0 h01 h12 h23 h3 with
    ⟨i, j, hij, hclose⟩
  refine ⟨l.get (idx i), hmem i, l.get (idx j), hmem j, ?_, hclose⟩
  intro hxy
  have hidx : idx i = idx j := hnodup.get_inj_iff.mp hxy
  exact hij (Fin.cast_injective hlen.symm hidx)

end CloseDirection
end TheoremOneEndToEnd
end Lollipop

/-!
Paulsen's five-circle linear algebra obstruction.

The manuscript appendix proves that five pairwise non-intriguing circles
cannot exist by translating them to five vectors in `R^4` with Gram values
`1` on the diagonal and in `(-1, 0)` off the diagonal for a symmetric
indefinite bilinear form.  This module formalizes the circle-vector
calculation from centers/radii and distance inequalities, plus the
linear-algebraic contradiction.  The remaining Euclidean boundary is proving
that the manuscript's non-intriguing circle relation supplies those distance
inequalities.
-/

namespace Lollipop
namespace TheoremOneEndToEnd
namespace PaulsenLinearAlgebra

open BigOperators

abbrev R4 := Fin 4 → ℝ

abbrev R2 := Fin 2 → ℝ

/-- The Euclidean dot product on the coordinate model `Fin 2 -> R`. -/
def dot2 (x y : R2) : ℝ :=
  x 0 * y 0 + x 1 * y 1

/-- Squared norm in the coordinate model `Fin 2 -> R`. -/
def normSq2 (x : R2) : ℝ :=
  dot2 x x

/-- Squared Euclidean distance in the coordinate model `Fin 2 -> R`. -/
def distSq2 (x y : R2) : ℝ :=
  normSq2 (x - y)

theorem distSq2_symm (x y : R2) :
    distSq2 x y = distSq2 y x := by
  unfold distSq2 normSq2 dot2
  simp [Pi.sub_apply]
  ring

/-- Paulsen's obtuse-intersection distance condition for two circles. -/
def circleObtuseCondition (r s : ℝ) (x y : R2) : Prop :=
  r ^ 2 + s ^ 2 < distSq2 x y ∧ distSq2 x y < (r + s) ^ 2

/-- The circle relation corresponding to the manuscript's "intriguing"
condition at the level needed by Paulsen's appendix: a pair is intriguing
unless it satisfies the strict obtuse-intersection distance condition. -/
def circleIntriguingPair (r s : ℝ) (x y : R2) : Prop :=
  ¬ circleObtuseCondition r s x y

/-- The canonical circle-coordinate intriguing relation on an indexed family. -/
def circleIntriguing {V : Type*}
    (center : V → R2) (radius : V → ℝ) (i j : V) : Prop :=
  circleIntriguingPair (radius i) (radius j) (center i) (center j)

theorem circleObtuseCondition_symm
    (r s : ℝ) (x y : R2) :
    circleObtuseCondition r s x y ↔
      circleObtuseCondition s r y x := by
  unfold circleObtuseCondition
  rw [distSq2_symm y x]
  constructor
  · intro h
    constructor <;> nlinarith [h.1, h.2]
  · intro h
    constructor <;> nlinarith [h.1, h.2]

theorem circleIntriguingPair_symm
    (r s : ℝ) (x y : R2) :
    circleIntriguingPair r s x y ↔ circleIntriguingPair s r y x := by
  unfold circleIntriguingPair
  rw [circleObtuseCondition_symm]

theorem circleIntriguing_symm {V : Type*}
    (center : V → R2) (radius : V → ℝ) (i j : V) :
    circleIntriguing center radius i j ↔ circleIntriguing center radius j i := by
  exact circleIntriguingPair_symm (radius i) (radius j) (center i) (center j)

theorem circleObtuseCondition_of_not_circleIntriguing {V : Type*}
    (center : V → R2) (radius : V → ℝ) {i j : V}
    (h : ¬ circleIntriguing center radius i j) :
    circleObtuseCondition (radius i) (radius j) (center i) (center j) := by
  classical
  exact of_not_not h

/-- Paulsen's symmetric bilinear form on `R^4`, written as
`(α, β, x₁, x₂)`. -/
noncomputable def lorentzForm (x y : R4) : ℝ :=
  (2 : ℝ)⁻¹ * x 0 * y 1 +
    (2 : ℝ)⁻¹ * x 1 * y 0 +
      x 2 * y 2 + x 3 * y 3

/-- The vector attached to a circle with center `x` and radius `r` in
Paulsen's appendix: `(1/r) * (1, r^2 - |x|^2, x)`. -/
noncomputable def circleVec (r : ℝ) (x : R2) : R4
  | 0 => r⁻¹
  | 1 => r⁻¹ * (r ^ 2 - normSq2 x)
  | 2 => r⁻¹ * x 0
  | 3 => r⁻¹ * x 1

@[simp]
theorem circleVec_zero (r : ℝ) (x : R2) :
    circleVec r x 0 = r⁻¹ := rfl

@[simp]
theorem circleVec_one (r : ℝ) (x : R2) :
    circleVec r x 1 = r⁻¹ * (r ^ 2 - normSq2 x) := rfl

@[simp]
theorem circleVec_two (r : ℝ) (x : R2) :
    circleVec r x 2 = r⁻¹ * x 0 := rfl

@[simp]
theorem circleVec_three (r : ℝ) (x : R2) :
    circleVec r x 3 = r⁻¹ * x 1 := rfl

theorem circleVec_first_pos {r : ℝ} (hr : 0 < r) (x : R2) :
    0 < circleVec r x 0 := by
  simp [inv_pos.mpr hr]

/-- Direct calculation: Paulsen's vector has Gram value `1` with itself. -/
theorem lorentzForm_circleVec_self {r : ℝ} (x : R2) (hr : r ≠ 0) :
    lorentzForm (circleVec r x) (circleVec r x) = 1 := by
  unfold lorentzForm circleVec normSq2 dot2
  field_simp [hr]
  ring

/-- Direct calculation of the off-diagonal Gram value for two circle vectors. -/
theorem lorentzForm_circleVec_pair
    {r s : ℝ} (x y : R2) (hr : r ≠ 0) (hs : s ≠ 0) :
    lorentzForm (circleVec r x) (circleVec s y) =
      (r ^ 2 + s ^ 2 - distSq2 x y) / (2 * r * s) := by
  unfold lorentzForm circleVec distSq2 normSq2 dot2
  field_simp [hr, hs]
  simp [Pi.sub_apply]
  ring_nf

/-- The lower distance inequality in Paulsen's obtuse-intersection condition
forces the off-diagonal Gram value to be negative. -/
theorem lorentzForm_circleVec_pair_neg
    {r s : ℝ} (x y : R2) (hr : 0 < r) (hs : 0 < s)
    (hdist : r ^ 2 + s ^ 2 < distSq2 x y) :
    lorentzForm (circleVec r x) (circleVec s y) < 0 := by
  rw [lorentzForm_circleVec_pair x y (ne_of_gt hr) (ne_of_gt hs)]
  have hden : 0 < 2 * r * s := by positivity
  have hnum : r ^ 2 + s ^ 2 - distSq2 x y < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum hden

/-- The upper distance inequality in Paulsen's obtuse-intersection condition
forces the off-diagonal Gram value to be greater than `-1`. -/
theorem lorentzForm_circleVec_pair_gt_neg_one
    {r s : ℝ} (x y : R2) (hr : 0 < r) (hs : 0 < s)
    (hdist : distSq2 x y < (r + s) ^ 2) :
    -1 < lorentzForm (circleVec r x) (circleVec s y) := by
  rw [lorentzForm_circleVec_pair x y (ne_of_gt hr) (ne_of_gt hs)]
  have hden : 0 < 2 * r * s := by positivity
  have hnum : -(2 * r * s) < r ^ 2 + s ^ 2 - distSq2 x y := by
    nlinarith
  have hdiv := div_lt_div_of_pos_right hnum hden
  have hminus : (-(2 * r * s)) / (2 * r * s) = -1 := by
    field_simp [ne_of_gt hden]
  linarith

/-- Circles that meet have Gram entry at least `-1`. -/
theorem lorentzForm_circleVec_pair_ge_neg_one
    {r s : ℝ} (x y : R2) (hr : 0 < r) (hs : 0 < s)
    (hdist : distSq2 x y ≤ (r + s) ^ 2) :
    -1 ≤ lorentzForm (circleVec r x) (circleVec s y) := by
  rw [lorentzForm_circleVec_pair x y (ne_of_gt hr) (ne_of_gt hs)]
  have hden : 0 < 2 * r * s := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

theorem lorentzForm_symm (x y : R4) :
    lorentzForm x y = lorentzForm y x := by
  unfold lorentzForm
  ring_nf

theorem lorentzForm_add_left (x y z : R4) :
    lorentzForm (x + y) z = lorentzForm x z + lorentzForm y z := by
  unfold lorentzForm
  simp [Pi.add_apply]
  ring_nf

theorem lorentzForm_add_right (x y z : R4) :
    lorentzForm x (y + z) = lorentzForm x y + lorentzForm x z := by
  rw [lorentzForm_symm x (y + z), lorentzForm_add_left, lorentzForm_symm y x,
    lorentzForm_symm z x]

theorem lorentzForm_smul_left (a : ℝ) (x y : R4) :
    lorentzForm (a • x) y = a * lorentzForm x y := by
  unfold lorentzForm
  simp [Pi.smul_apply]
  ring_nf

theorem lorentzForm_sum_left {ι : Type*}
    (s : Finset ι) (f : ι → R4) (w : R4) :
    lorentzForm (∑ i ∈ s, f i) w = ∑ i ∈ s, lorentzForm (f i) w := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [lorentzForm]
  · intro a s has hs
    simp [has, hs, lorentzForm_add_left]

theorem lorentzForm_sum_right {ι : Type*}
    (s : Finset ι) (w : R4) (f : ι → R4) :
    lorentzForm w (∑ i ∈ s, f i) = ∑ i ∈ s, lorentzForm w (f i) := by
  calc
    lorentzForm w (∑ i ∈ s, f i) =
        lorentzForm (∑ i ∈ s, f i) w := lorentzForm_symm w _
    _ = ∑ i ∈ s, lorentzForm (f i) w := lorentzForm_sum_left s f w
    _ = ∑ i ∈ s, lorentzForm w (f i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact lorentzForm_symm (f i) w

theorem lorentzForm_weighted_sum_left {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (f : ι → R4) (w : R4) :
    lorentzForm (∑ i ∈ s, a i • f i) w =
      ∑ i ∈ s, a i * lorentzForm (f i) w := by
  rw [lorentzForm_sum_left]
  apply Finset.sum_congr rfl
  intro i _hi
  exact lorentzForm_smul_left (a i) (f i) w

theorem lorentzForm_weighted_sum_sum {ι κ : Type*}
    (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (f : ι → R4) (g : κ → R4) :
    lorentzForm (∑ i ∈ s, a i • f i) (∑ j ∈ t, g j) =
      ∑ i ∈ s, ∑ j ∈ t, a i * lorentzForm (f i) (g j) := by
  rw [lorentzForm_weighted_sum_left]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [lorentzForm_sum_right]
  rw [Finset.mul_sum]

/-- A finite sum of strictly negative real terms is strictly negative when the
indexing finset is nonempty. -/
theorem Finset.sum_lt_zero_of_nonempty_of_forall_neg {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i < 0) :
    (∑ i ∈ s, f i) < 0 := by
  have hpos :
      0 < ∑ i ∈ s, -f i := by
    exact Finset.sum_pos (fun i hi => neg_pos.mpr (hf i hi)) hs
  have hneg : 0 < -(∑ i ∈ s, f i) := by
    simpa [Finset.sum_neg_distrib] using hpos
  exact neg_pos.mp hneg

theorem Finset.sum_lt_zero_of_nonempty_of_forall_neg₂ {ι κ : Type*}
    {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : ι → κ → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t, f i j < 0) :
    (∑ i ∈ s, ∑ j ∈ t, f i j) < 0 := by
  refine Finset.sum_lt_zero_of_nonempty_of_forall_neg hs
    (fun i => ∑ j ∈ t, f i j) ?_
  intro i hi
  exact Finset.sum_lt_zero_of_nonempty_of_forall_neg ht
    (fun j => f i j) (hf i hi)

/-- The contradiction in Paulsen's proof once a nontrivial relation has already
been split into positive coefficients on two disjoint nonempty sides, and the
left side has at most two vectors. -/
theorem splitRelation_contradiction
    (v : Fin 5 → R4)
    (hself : ∀ i : Fin 5, lorentzForm (v i) (v i) = 1)
    (hneg : ∀ i j : Fin 5, i ≠ j → lorentzForm (v i) (v j) < 0)
    (hge_neg_one : ∀ i j : Fin 5, i ≠ j → -1 ≤ lorentzForm (v i) (v j))
    (P N : Finset (Fin 5))
    (hPnonempty : P.Nonempty) (hNnonempty : N.Nonempty)
    (hdisj : Disjoint P N) (hPle : P.card ≤ 2)
    (a b : Fin 5 → ℝ)
    (ha : ∀ i ∈ P, 0 < a i)
    (hb : ∀ j ∈ N, 0 < b j)
    (hrel : ∑ i ∈ P, a i • v i = ∑ j ∈ N, b j • v j) :
    False := by
  classical
  let w : R4 := ∑ i ∈ P, v i
  have hleft_nonneg :
      0 ≤ lorentzForm (∑ i ∈ P, a i • v i) w := by
    have hPcard_pos : 0 < P.card := Finset.card_pos.mpr hPnonempty
    have hPcard : P.card = 1 ∨ P.card = 2 := by omega
    rcases hPcard with hcard | hcard
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
      subst P
      simp only [Finset.sum_singleton] at *
      have hw : w = v p := by simp [w]
      rw [hw, lorentzForm_smul_left, hself p]
      exact le_of_lt (by simpa using ha p (by simp))
    · obtain ⟨p, q, hpq, hP⟩ := Finset.card_eq_two.mp hcard
      subst P
      have hpq' : p ≠ q := hpq
      have hqp' : q ≠ p := Ne.symm hpq
      have hpair_symm : lorentzForm (v q) (v p) = lorentzForm (v p) (v q) :=
        lorentzForm_symm (v q) (v p)
      have hfactor_nonneg :
          0 ≤ 1 + lorentzForm (v p) (v q) := by
        linarith [hge_neg_one p q hpq']
      have hcoef_pos : 0 < a p + a q := by
        exact add_pos (ha p (by simp [hpq'])) (ha q (by simp [hqp']))
      have hleft_eq :
          lorentzForm (∑ i ∈ ({p, q} : Finset (Fin 5)), a i • v i) w =
            (a p + a q) * (1 + lorentzForm (v p) (v q)) := by
        have hw : w = v p + v q := by
          simp [w, hpq']
        rw [hw]
        simp [hpq', lorentzForm_add_left, lorentzForm_add_right,
          lorentzForm_smul_left, hself p, hself q, hpair_symm]
        ring
      rw [hleft_eq]
      exact mul_nonneg hcoef_pos.le hfactor_nonneg
  have hright_neg :
      lorentzForm (∑ j ∈ N, b j • v j) w < 0 := by
    unfold w
    rw [lorentzForm_weighted_sum_sum]
    exact Finset.sum_lt_zero_of_nonempty_of_forall_neg₂ hNnonempty hPnonempty
      (fun j i => b j * lorentzForm (v j) (v i)) (by
        intro j hj i hi
        have hji : j ≠ i := by
          intro hji
          subst i
          exact (Finset.disjoint_left.mp hdisj) hi hj
        exact mul_neg_of_pos_of_neg (hb j hj) (hneg j i hji))
  have heq :
      lorentzForm (∑ i ∈ P, a i • v i) w =
        lorentzForm (∑ j ∈ N, b j • v j) w := by
    rw [hrel]
  linarith

/-- Any five vectors in Paulsen's `R^4` are linearly dependent. -/
theorem not_linearIndependent_fin_five_R4 (v : Fin 5 → R4) :
    ¬ LinearIndependent ℝ v := by
  intro hlin
  have hle := hlin.fintype_card_le_finrank
  norm_num [R4, Module.finrank_fin_fun] at hle

/-- A nonzero linear relation among vectors whose first coordinates are all
positive has at least one positive and one negative coefficient.  This is the
formal version of the appendix sentence justifying that both sides of the
split relation are nonempty. -/
theorem relation_has_pos_and_neg_coefficients
    (v : Fin 5 → R4) (hfirst : ∀ i : Fin 5, 0 < v i 0)
    (c : Fin 5 → ℝ)
    (hrel : ∑ i : Fin 5, c i • v i = 0)
    (hnonzero : ∃ i : Fin 5, c i ≠ 0) :
    (∃ i : Fin 5, 0 < c i) ∧ (∃ i : Fin 5, c i < 0) := by
  classical
  have hcoord : ∑ i : Fin 5, c i * v i 0 = 0 := by
    have h := congr_fun hrel 0
    simpa [Finset.sum_apply, Pi.smul_apply] using h
  have hweighted_nonzero : ∃ i : Fin 5, c i * v i 0 ≠ 0 := by
    rcases hnonzero with ⟨i, hi⟩
    refine ⟨i, mul_ne_zero hi ?_⟩
    exact ne_of_gt (hfirst i)
  have hweighted_nonzero_univ :
      ∃ i ∈ (Finset.univ : Finset (Fin 5)), c i * v i 0 ≠ 0 := by
    rcases hweighted_nonzero with ⟨i, hi⟩
    exact ⟨i, by simp, hi⟩
  constructor
  · rcases Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (s := (Finset.univ : Finset (Fin 5)))
      (fun i : Fin 5 => c i * v i 0) hcoord hweighted_nonzero_univ with
      ⟨i, _hi_mem, hi⟩
    refine ⟨i, ?_⟩
    nlinarith [hfirst i]
  · have hcoord_neg : ∑ i : Fin 5, -(c i * v i 0) = 0 := by
      simp [Finset.sum_neg_distrib, hcoord]
    have hweighted_neg_nonzero :
        ∃ i ∈ (Finset.univ : Finset (Fin 5)), -(c i * v i 0) ≠ 0 := by
      rcases hweighted_nonzero with ⟨i, hi⟩
      exact ⟨i, by simp, neg_ne_zero.mpr hi⟩
    rcases Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (s := (Finset.univ : Finset (Fin 5)))
      (fun i : Fin 5 => -(c i * v i 0))
      hcoord_neg hweighted_neg_nonzero with ⟨i, _hi_mem, hi⟩
    refine ⟨i, ?_⟩
    nlinarith [hfirst i]

/-- Split a nonzero relation into positive coefficients on the positive and
negative coefficient supports. -/
theorem relation_split
    (v : Fin 5 → R4) (c : Fin 5 → ℝ)
    (hrel : ∑ i : Fin 5, c i • v i = 0) :
    let P : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < c i)
    let N : Finset (Fin 5) := Finset.univ.filter (fun i => c i < 0)
    Disjoint P N ∧
      (∑ i ∈ P, c i • v i) = ∑ j ∈ N, (-c j) • v j := by
  classical
  intro P N
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro i hiP hiN
    simp [P] at hiP
    simp [N] at hiN
    linarith
  have hterm_zero :
      ∀ i : Fin 5, i ∉ P → i ∉ N → c i = 0 := by
    intro i hiP hiN
    simp [P] at hiP
    simp [N] at hiN
    linarith
  have hsum_union :
      (∑ i : Fin 5, c i • v i) =
        ∑ i ∈ P ∪ N, c i • v i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ (P ∪ N)) ?_
    intro i _hiuniv hi_union
    have hiP : i ∉ P := by
      intro hi
      exact hi_union (Finset.mem_union.mpr (Or.inl hi))
    have hiN : i ∉ N := by
      intro hi
      exact hi_union (Finset.mem_union.mpr (Or.inr hi))
    simp [hterm_zero i hiP hiN]
  have hsumPN :
      (∑ i ∈ P, c i • v i) + (∑ i ∈ N, c i • v i) = 0 := by
    rw [hsum_union, Finset.sum_union hdisj] at hrel
    simpa using hrel
  have hP_eq_negN :
      (∑ i ∈ P, c i • v i) = -(∑ i ∈ N, c i • v i) := by
    simpa [eq_neg_iff_add_eq_zero] using hsumPN
  refine ⟨hdisj, ?_⟩
  rw [hP_eq_negN]
  simp [Finset.sum_neg_distrib]

/-- The abstract five-vector obstruction behind Paulsen's forced-intriguing
pair theorem.  The Euclidean circle computation supplies the hypotheses:
positive first coordinate, diagonal Gram value `1`, and off-diagonal Gram
values in `(-1, 0)`. -/
theorem no_paulsen_gram_five
    (v : Fin 5 → R4)
    (hfirst : ∀ i : Fin 5, 0 < v i 0)
    (hself : ∀ i : Fin 5, lorentzForm (v i) (v i) = 1)
    (hneg : ∀ i j : Fin 5, i ≠ j → lorentzForm (v i) (v j) < 0)
    (hge_neg_one : ∀ i j : Fin 5, i ≠ j → -1 ≤ lorentzForm (v i) (v j)) :
    False := by
  classical
  obtain ⟨c, hrel, hnonzero⟩ :=
    Fintype.not_linearIndependent_iff.mp (not_linearIndependent_fin_five_R4 v)
  let P : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < c i)
  let N : Finset (Fin 5) := Finset.univ.filter (fun i => c i < 0)
  have hposneg := relation_has_pos_and_neg_coefficients v hfirst c hrel hnonzero
  have hPnonempty : P.Nonempty := by
    rcases hposneg.1 with ⟨i, hi⟩
    exact ⟨i, by simp [P, hi]⟩
  have hNnonempty : N.Nonempty := by
    rcases hposneg.2 with ⟨i, hi⟩
    exact ⟨i, by simp [N, hi]⟩
  have hsplit := relation_split v c hrel
  dsimp only at hsplit
  change
    Disjoint P N ∧
      (∑ i ∈ P, c i • v i) = ∑ j ∈ N, (-c j) • v j at hsplit
  have hdisj : Disjoint P N := hsplit.1
  have hrel_split :
      (∑ i ∈ P, c i • v i) = ∑ j ∈ N, (-c j) • v j :=
    hsplit.2
  have haP : ∀ i ∈ P, 0 < c i := by
    intro i hi
    simpa [P] using hi
  have hbN : ∀ j ∈ N, 0 < -c j := by
    intro j hj
    have : c j < 0 := by simpa [N] using hj
    linarith
  have hcard_union_le : (P ∪ N).card ≤ 5 := by
    simpa using Finset.card_le_univ (P ∪ N)
  have hcard_sum_le : P.card + N.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact hcard_union_le
  have hsmall : P.card ≤ 2 ∨ N.card ≤ 2 := by
    by_contra h
    push Not at h
    omega
  rcases hsmall with hPle | hNle
  · exact splitRelation_contradiction v hself hneg hge_neg_one
      P N hPnonempty hNnonempty hdisj hPle c (fun j => -c j)
      haP hbN hrel_split
  · have hrel_split_symm :
        (∑ j ∈ N, (-c j) • v j) = ∑ i ∈ P, c i • v i :=
      hrel_split.symm
    exact splitRelation_contradiction v hself hneg hge_neg_one
      N P hNnonempty hPnonempty hdisj.symm hNle
      (fun j => -c j) c hbN haP hrel_split_symm

universe u

/-- Data supplied by the Euclidean circle calculation for one five-element
subset.  If all five indexed objects were non-intriguing, these vectors would
satisfy Paulsen's impossible Gram conditions. -/
structure FiveSetPaulsenData {V : Type u} (intriguing : V → V → Prop)
    (t : Finset V) where
  enumerate : Fin 5 ≃ {x : V // x ∈ t}
  vec : Fin 5 → R4
  first_pos : ∀ i : Fin 5, 0 < vec i 0
  self_gram : ∀ i : Fin 5, lorentzForm (vec i) (vec i) = 1
  nonintriguing_gram_neg :
    ∀ i j : Fin 5, i ≠ j →
      ¬ intriguing (enumerate i) (enumerate j) →
        lorentzForm (vec i) (vec j) < 0
  nonintriguing_gram_gt_neg_one :
    ∀ i j : Fin 5, i ≠ j →
      ¬ intriguing (enumerate i) (enumerate j) →
        -1 < lorentzForm (vec i) (vec j)

/-- Circle-coordinate data for one five-element subset, in exactly the
distance-inequality form used by Paulsen's appendix. -/
structure FiveSetPaulsenCircleData {V : Type u} (intriguing : V → V → Prop)
    (t : Finset V) where
  enumerate : Fin 5 ≃ {x : V // x ∈ t}
  center : Fin 5 → R2
  radius : Fin 5 → ℝ
  radius_pos : ∀ i : Fin 5, 0 < radius i
  nonintriguing_dist_low :
    ∀ i j : Fin 5, i ≠ j →
      ¬ intriguing (enumerate i) (enumerate j) →
        radius i ^ 2 + radius j ^ 2 < distSq2 (center i) (center j)
  nonintriguing_dist_high :
    ∀ i j : Fin 5, i ≠ j →
      ¬ intriguing (enumerate i) (enumerate j) →
        distSq2 (center i) (center j) < (radius i + radius j) ^ 2

namespace FiveSetPaulsenData

/-- Build Paulsen five-set data from the circle-coordinate calculation in the
appendix.  The two distance inequalities are exactly
`r_i^2 + r_j^2 < |x_i - x_j|^2 < (r_i + r_j)^2` for non-intriguing pairs. -/
noncomputable def ofCircleCoordinates
    {V : Type u} {intriguing : V → V → Prop} {t : Finset V}
    (enumerate : Fin 5 ≃ {x : V // x ∈ t})
    (center : Fin 5 → R2) (radius : Fin 5 → ℝ)
    (radius_pos : ∀ i : Fin 5, 0 < radius i)
    (nonintriguing_dist_low :
      ∀ i j : Fin 5, i ≠ j →
        ¬ intriguing (enumerate i) (enumerate j) →
          radius i ^ 2 + radius j ^ 2 < distSq2 (center i) (center j))
    (nonintriguing_dist_high :
      ∀ i j : Fin 5, i ≠ j →
        ¬ intriguing (enumerate i) (enumerate j) →
          distSq2 (center i) (center j) < (radius i + radius j) ^ 2) :
    FiveSetPaulsenData intriguing t where
  enumerate := enumerate
  vec := fun i => circleVec (radius i) (center i)
  first_pos := by
    intro i
    exact circleVec_first_pos (radius_pos i) (center i)
  self_gram := by
    intro i
    exact lorentzForm_circleVec_self (center i) (ne_of_gt (radius_pos i))
  nonintriguing_gram_neg := by
    intro i j hij hnon
    exact lorentzForm_circleVec_pair_neg (center i) (center j)
      (radius_pos i) (radius_pos j)
      (nonintriguing_dist_low i j hij hnon)
  nonintriguing_gram_gt_neg_one := by
    intro i j hij hnon
    exact lorentzForm_circleVec_pair_gt_neg_one (center i) (center j)
      (radius_pos i) (radius_pos j)
      (nonintriguing_dist_high i j hij hnon)

end FiveSetPaulsenData

namespace FiveSetPaulsenCircleData

/-- Convert circle-coordinate five-set data to Paulsen vector data. -/
noncomputable def toFiveSetPaulsenData
    {V : Type u} {intriguing : V → V → Prop} {t : Finset V}
    (D : FiveSetPaulsenCircleData intriguing t) :
    FiveSetPaulsenData intriguing t :=
  FiveSetPaulsenData.ofCircleCoordinates
    D.enumerate D.center D.radius D.radius_pos
    D.nonintriguing_dist_low D.nonintriguing_dist_high

end FiveSetPaulsenCircleData

/-- Paulsen vector data on every five-element subset proves the manuscript's
forbidden-pair fact: every five contain an intriguing pair. -/
theorem intriguing_pair_in_every_five_of_paulsen_data
    {V : Type u} [DecidableEq V]
    (intriguing : V → V → Prop)
    (hdata : ∀ t : Finset V, t.card = 5 →
      FiveSetPaulsenData intriguing t) :
    ∀ t : Finset V, t.card = 5 →
      ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ intriguing x y := by
  classical
  intro t ht
  by_contra hnone
  have hnot_intr :
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ intriguing x y := by
    intro x hx y hy hxy hxy_intr
    exact hnone ⟨x, hx, y, hy, hxy, hxy_intr⟩
  let D := hdata t ht
  have hneg :
      ∀ i j : Fin 5, i ≠ j → lorentzForm (D.vec i) (D.vec j) < 0 := by
    intro i j hij
    refine D.nonintriguing_gram_neg i j hij ?_
    have hne_val : (D.enumerate i : V) ≠ D.enumerate j := by
      intro hval
      exact hij (D.enumerate.injective (Subtype.ext hval))
    exact hnot_intr (D.enumerate i) (D.enumerate i).property
      (D.enumerate j) (D.enumerate j).property hne_val
  have hgt :
      ∀ i j : Fin 5, i ≠ j → -1 < lorentzForm (D.vec i) (D.vec j) := by
    intro i j hij
    refine D.nonintriguing_gram_gt_neg_one i j hij ?_
    have hne_val : (D.enumerate i : V) ≠ D.enumerate j := by
      intro hval
      exact hij (D.enumerate.injective (Subtype.ext hval))
    exact hnot_intr (D.enumerate i) (D.enumerate i).property
      (D.enumerate j) (D.enumerate j).property hne_val
  exact no_paulsen_gram_five D.vec D.first_pos D.self_gram hneg (fun i j h => (hgt i j h).le)

end PaulsenLinearAlgebra
end TheoremOneEndToEnd
end Lollipop

/-!
Geometric-input reduction with Paulsen's five-circle obstruction internalized.

`GeometricReduction.lean` asks directly for the manuscript fact that every
five lollipops contain an intriguing pair.  This module replaces that one
field by Paulsen vector data, by circle-coordinate distance data on each
five-element subset, or by one global circle-coordinate model per arrangement,
and derives the forbidden-pair field using
`PaulsenLinearAlgebra.no_paulsen_gram_five`.
-/

namespace Lollipop
namespace TheoremOneEndToEnd

open BigOperators

universe u

/-- Geometric upper-bound data where the `K_5`-free input is supplied through
Paulsen's linear-algebra witnesses rather than as a bare hypothesis. -/
structure PairwisePaulsenGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  close : Fin nNat → Fin nNat → Prop
  intriguing : Fin nNat → Fin nNat → Prop
  [close_decidable : DecidableRel close]
  [intriguing_decidable : DecidableRel intriguing]
  close_symm : ∀ i j : Fin nNat, close i j ↔ close j i
  intriguing_symm : ∀ i j : Fin nNat, intriguing i j ↔ intriguing j i
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close : ∀ i j : Fin nNat, i < j → close i j → cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j → intriguing i j → cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j → close i j → intriguing i j → cross i j ≤ 4
  close_pair_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ close i j
  paulsen_data_in_every_five :
    ∀ t : Finset (Fin nNat), t.card = 5 →
      PaulsenLinearAlgebra.FiveSetPaulsenData intriguing t
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Geometric upper-bound data where Paulsen's five-set input is supplied in
the circle-coordinate form used in the appendix: centers, positive radii, and
the two obtuse-intersection distance inequalities for non-intriguing pairs. -/
structure PairwisePaulsenCircleGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  close : Fin nNat → Fin nNat → Prop
  intriguing : Fin nNat → Fin nNat → Prop
  [close_decidable : DecidableRel close]
  [intriguing_decidable : DecidableRel intriguing]
  close_symm : ∀ i j : Fin nNat, close i j ↔ close j i
  intriguing_symm : ∀ i j : Fin nNat, intriguing i j ↔ intriguing j i
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close : ∀ i j : Fin nNat, i < j → close i j → cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j → intriguing i j → cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j → close i j → intriguing i j → cross i j ≤ 4
  close_pair_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ close i j
  paulsen_circle_data_in_every_five :
    ∀ t : Finset (Fin nNat), t.card = 5 →
      PaulsenLinearAlgebra.FiveSetPaulsenCircleData intriguing t
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Geometric upper-bound data with one global circle-coordinate model.  From
global centers/radii and the two distance inequalities for every
non-intriguing pair, Lean builds the five-set Paulsen circle data for every
five-subset. -/
structure PairwiseGlobalCircleGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  close : Fin nNat → Fin nNat → Prop
  intriguing : Fin nNat → Fin nNat → Prop
  [close_decidable : DecidableRel close]
  [intriguing_decidable : DecidableRel intriguing]
  close_symm : ∀ i j : Fin nNat, close i j ↔ close j i
  intriguing_symm : ∀ i j : Fin nNat, intriguing i j ↔ intriguing j i
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  nonintriguing_dist_low :
    ∀ i j : Fin nNat, i ≠ j → ¬ intriguing i j →
      radius i ^ 2 + radius j ^ 2 <
        PaulsenLinearAlgebra.distSq2 (center i) (center j)
  nonintriguing_dist_high :
    ∀ i j : Fin nNat, i ≠ j → ¬ intriguing i j →
      PaulsenLinearAlgebra.distSq2 (center i) (center j) <
        (radius i + radius j) ^ 2
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close : ∀ i j : Fin nNat, i < j → close i j → cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j → intriguing i j → cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j → close i j → intriguing i j → cross i j ≤ 4
  close_pair_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ close i j
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Geometric upper-bound data with one global circle-coordinate model and the
intriguing relation fixed to the canonical Paulsen circle relation
`circleIntriguing center radius`.  This removes the separate
non-intriguing-distance implication field: it is true by definition of the
relation. -/
structure PairwiseCanonicalCircleGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  close : Fin nNat → Fin nNat → Prop
  [close_decidable : DecidableRel close]
  close_symm : ∀ i j : Fin nNat, close i j ↔ close j i
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close : ∀ i j : Fin nNat, i < j → close i j → cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j →
      PaulsenLinearAlgebra.circleIntriguing center radius i j →
        cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j → close i j →
      PaulsenLinearAlgebra.circleIntriguing center radius i j →
        cross i j ≤ 4
  close_pair_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ close i j
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Strongest current upper-bound data: one global circle-coordinate model for
the circle part and one global normalized direction model for stems.  The
`close` and `intriguing` relations are fixed to the canonical relations from
those coordinates; Lean derives both finite forbidden-pair facts. -/
structure PairwiseCanonicalGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  direction : Fin nNat → ℝ
  direction_nonneg : ∀ i : Fin nNat, 0 ≤ direction i
  direction_lt_one : ∀ i : Fin nNat, direction i < 1
  direction_order_data_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      CloseDirection.FourSetCyclicOrderData direction t
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_general : ∀ i j : Fin nNat, i < j → cross i j ≤ 7
  cross_le_close :
    ∀ i j : Fin nNat, i < j →
      CloseDirection.cyclicClose direction i j →
        cross i j ≤ 5
  cross_le_intriguing :
    ∀ i j : Fin nNat, i < j →
      PaulsenLinearAlgebra.circleIntriguing center radius i j →
        cross i j ≤ 5
  cross_le_close_intriguing :
    ∀ i j : Fin nNat, i < j →
      CloseDirection.cyclicClose direction i j →
      PaulsenLinearAlgebra.circleIntriguing center radius i j →
        cross i j ≤ 4
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- The manuscript's four pairwise crossing-count cases as one canonical
table, after `close` and `intriguing` have both been fixed to their coordinate
definitions. -/
noncomputable def canonicalCrossingCaseBound
    {n : Nat}
    (direction : Fin n → ℝ)
    (center : Fin n → PaulsenLinearAlgebra.R2)
    (radius : Fin n → ℝ)
    (i j : Fin n) : Rat := by
  classical
  exact
    if CloseDirection.cyclicClose direction i j then
      if PaulsenLinearAlgebra.circleIntriguing center radius i j then 4 else 5
    else if PaulsenLinearAlgebra.circleIntriguing center radius i j then
      5
    else
      7

/-- Stronger canonical geometric upper-bound data where the pointwise
crossing estimate is supplied as the single four-case table
`canonicalCrossingCaseBound`.  Lean derives the four separate crossing
inequality fields used by the older geometric reduction. -/
structure PairwiseCanonicalCaseBoundGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  direction : Fin nNat → ℝ
  direction_nonneg : ∀ i : Fin nNat, 0 ≤ direction i
  direction_lt_one : ∀ i : Fin nNat, direction i < 1
  direction_order_data_in_every_four :
    ∀ t : Finset (Fin nNat), t.card = 4 →
      CloseDirection.FourSetCyclicOrderData direction t
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_case :
    ∀ i j : Fin nNat, i < j →
      cross i j ≤ canonicalCrossingCaseBound direction center radius i j
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Strongest current coordinate upper-bound data.  It supplies one global
circle-coordinate model, one global normalized direction map, and one
canonical four-case crossing table.  Lean now derives close-pair-in-four by
sorting each four-subset, so no per-four direction-order certificate is
needed. -/
structure PairwiseCanonicalCoordinateGeometricLollipopUpper where
  nNat : Nat
  crossings : Rat
  regions : Rat
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  direction : Fin nNat → ℝ
  direction_nonneg : ∀ i : Fin nNat, 0 ≤ direction i
  direction_lt_one : ∀ i : Fin nNat, direction i < 1
  cross : Fin nNat → Fin nNat → Rat
  crossings_le_pairSum : crossings ≤ pairSum nNat cross
  cross_le_case :
    ∀ i j : Fin nNat, i < j →
      cross i j ≤ canonicalCrossingCaseBound direction center radius i j
  regions_eq : regions = crossings + (nNat : Rat) + 1

/-- Strongest current exact pairwise-count upper data.  It supplies pairwise
crossing counts directly and the generic region equation in the exact
pair-sum form, so Lean fills the older total-crossing field and
`crossings <= pairSum cross` automatically. -/
structure PairwiseCanonicalExactCoordinateGeometricLollipopUpper where
  nNat : Nat
  regions : Rat
  center : Fin nNat → PaulsenLinearAlgebra.R2
  radius : Fin nNat → ℝ
  radius_pos : ∀ i : Fin nNat, 0 < radius i
  direction : Fin nNat → ℝ
  direction_nonneg : ∀ i : Fin nNat, 0 ≤ direction i
  direction_lt_one : ∀ i : Fin nNat, direction i < 1
  cross : Fin nNat → Fin nNat → Rat
  cross_le_case :
    ∀ i j : Fin nNat, i < j →
      cross i j ≤ canonicalCrossingCaseBound direction center radius i j
  regions_eq_pairSum : regions = pairSum nNat cross + (nNat : Rat) + 1

namespace PairwisePaulsenGeometricLollipopUpper

/-- Paulsen's formalized obstruction supplies the intriguing-pair-in-five
field needed by the existing geometric reduction. -/
theorem intriguing_pair_in_every_five
    (L : PairwisePaulsenGeometricLollipopUpper) :
    ∀ t : Finset (Fin L.nNat), t.card = 5 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ L.intriguing i j := by
  exact PaulsenLinearAlgebra.intriguing_pair_in_every_five_of_paulsen_data
    L.intriguing L.paulsen_data_in_every_five

/-- Forget the Paulsen witnesses after Lean has used them to derive the
five-set intriguing-pair theorem. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwisePaulsenGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper where
  nNat := L.nNat
  crossings := L.crossings
  regions := L.regions
  close := L.close
  intriguing := L.intriguing
  close_decidable := L.close_decidable
  intriguing_decidable := L.intriguing_decidable
  close_symm := L.close_symm
  intriguing_symm := L.intriguing_symm
  cross := L.cross
  crossings_le_pairSum := L.crossings_le_pairSum
  cross_le_general := L.cross_le_general
  cross_le_close := L.cross_le_close
  cross_le_intriguing := L.cross_le_intriguing
  cross_le_close_intriguing := L.cross_le_close_intriguing
  close_pair_in_every_four := L.close_pair_in_every_four
  intriguing_pair_in_every_five := L.intriguing_pair_in_every_five
  regions_eq := L.regions_eq

/-- Convert Paulsen-geometric data directly into the colored-graph certificate
used by the internalized colored Turan proof. -/
noncomputable def toPairwiseColoredGraphCertifiedLollipopUpper
    (L : PairwisePaulsenGeometricLollipopUpper) :
    PairwiseColoredGraphCertifiedLollipopUpper :=
  L.toPairwiseGeometricLollipopUpper.toPairwiseColoredGraphCertifiedLollipopUpper

end PairwisePaulsenGeometricLollipopUpper

namespace PairwisePaulsenCircleGeometricLollipopUpper

/-- Convert circle-coordinate Paulsen data to the vector-witness package. -/
noncomputable def toPairwisePaulsenGeometricLollipopUpper
    (L : PairwisePaulsenCircleGeometricLollipopUpper) :
    PairwisePaulsenGeometricLollipopUpper where
  nNat := L.nNat
  crossings := L.crossings
  regions := L.regions
  close := L.close
  intriguing := L.intriguing
  close_decidable := L.close_decidable
  intriguing_decidable := L.intriguing_decidable
  close_symm := L.close_symm
  intriguing_symm := L.intriguing_symm
  cross := L.cross
  crossings_le_pairSum := L.crossings_le_pairSum
  cross_le_general := L.cross_le_general
  cross_le_close := L.cross_le_close
  cross_le_intriguing := L.cross_le_intriguing
  cross_le_close_intriguing := L.cross_le_close_intriguing
  close_pair_in_every_four := L.close_pair_in_every_four
  paulsen_data_in_every_five := by
    intro t ht
    exact (L.paulsen_circle_data_in_every_five t ht).toFiveSetPaulsenData
  regions_eq := L.regions_eq

/-- Convert circle-coordinate Paulsen data into the existing geometric upper
certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwisePaulsenCircleGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwisePaulsenGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwisePaulsenCircleGeometricLollipopUpper

namespace PairwiseGlobalCircleGeometricLollipopUpper

/-- The five-set Paulsen circle data obtained by restricting the global
centers/radii to a five-element subset. -/
noncomputable def fiveSetPaulsenCircleData
    (L : PairwiseGlobalCircleGeometricLollipopUpper)
    (t : Finset (Fin L.nNat)) (ht : t.card = 5) :
    PaulsenLinearAlgebra.FiveSetPaulsenCircleData L.intriguing t where
  enumerate := (t.equivFinOfCardEq ht).symm
  center := fun i => L.center ((t.equivFinOfCardEq ht).symm i)
  radius := fun i => L.radius ((t.equivFinOfCardEq ht).symm i)
  radius_pos := by
    intro i
    exact L.radius_pos ((t.equivFinOfCardEq ht).symm i)
  nonintriguing_dist_low := by
    intro i j hij hnon
    have hne :
        (((t.equivFinOfCardEq ht).symm i : t) : Fin L.nNat) ≠
          (((t.equivFinOfCardEq ht).symm j : t) : Fin L.nNat) := by
      intro hval
      have hsub :
          ((t.equivFinOfCardEq ht).symm i : t) =
            ((t.equivFinOfCardEq ht).symm j : t) := Subtype.ext hval
      exact hij ((t.equivFinOfCardEq ht).symm.injective hsub)
    exact L.nonintriguing_dist_low
      (((t.equivFinOfCardEq ht).symm i : t) : Fin L.nNat)
      (((t.equivFinOfCardEq ht).symm j : t) : Fin L.nNat)
      hne hnon
  nonintriguing_dist_high := by
    intro i j hij hnon
    have hne :
        (((t.equivFinOfCardEq ht).symm i : t) : Fin L.nNat) ≠
          (((t.equivFinOfCardEq ht).symm j : t) : Fin L.nNat) := by
      intro hval
      have hsub :
          ((t.equivFinOfCardEq ht).symm i : t) =
            ((t.equivFinOfCardEq ht).symm j : t) := Subtype.ext hval
      exact hij ((t.equivFinOfCardEq ht).symm.injective hsub)
    exact L.nonintriguing_dist_high
      (((t.equivFinOfCardEq ht).symm i : t) : Fin L.nNat)
      (((t.equivFinOfCardEq ht).symm j : t) : Fin L.nNat)
      hne hnon

/-- Convert a global circle-coordinate model to the per-five-set
Paulsen-circle certificate package. -/
noncomputable def toPairwisePaulsenCircleGeometricLollipopUpper
    (L : PairwiseGlobalCircleGeometricLollipopUpper) :
    PairwisePaulsenCircleGeometricLollipopUpper where
  nNat := L.nNat
  crossings := L.crossings
  regions := L.regions
  close := L.close
  intriguing := L.intriguing
  close_decidable := L.close_decidable
  intriguing_decidable := L.intriguing_decidable
  close_symm := L.close_symm
  intriguing_symm := L.intriguing_symm
  cross := L.cross
  crossings_le_pairSum := L.crossings_le_pairSum
  cross_le_general := L.cross_le_general
  cross_le_close := L.cross_le_close
  cross_le_intriguing := L.cross_le_intriguing
  cross_le_close_intriguing := L.cross_le_close_intriguing
  close_pair_in_every_four := L.close_pair_in_every_four
  paulsen_circle_data_in_every_five := L.fiveSetPaulsenCircleData
  regions_eq := L.regions_eq

/-- Convert a global circle-coordinate model into the existing geometric upper
certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseGlobalCircleGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwisePaulsenCircleGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseGlobalCircleGeometricLollipopUpper

namespace PairwiseCanonicalCircleGeometricLollipopUpper

/-- Convert the canonical circle-coordinate model to the global-circle model
with an explicit intriguing relation and explicit distance-inequality fields. -/
noncomputable def toPairwiseGlobalCircleGeometricLollipopUpper
    (L : PairwiseCanonicalCircleGeometricLollipopUpper) :
    PairwiseGlobalCircleGeometricLollipopUpper := by
  classical
  exact
    { nNat := L.nNat
      crossings := L.crossings
      regions := L.regions
      close := L.close
      intriguing := PaulsenLinearAlgebra.circleIntriguing L.center L.radius
      close_decidable := L.close_decidable
      intriguing_decidable := inferInstance
      close_symm := L.close_symm
      intriguing_symm :=
        PaulsenLinearAlgebra.circleIntriguing_symm L.center L.radius
      center := L.center
      radius := L.radius
      radius_pos := L.radius_pos
      nonintriguing_dist_low := by
        intro i j _hij hnot
        exact (PaulsenLinearAlgebra.circleObtuseCondition_of_not_circleIntriguing
          L.center L.radius hnot).1
      nonintriguing_dist_high := by
        intro i j _hij hnot
        exact (PaulsenLinearAlgebra.circleObtuseCondition_of_not_circleIntriguing
          L.center L.radius hnot).2
      cross := L.cross
      crossings_le_pairSum := L.crossings_le_pairSum
      cross_le_general := L.cross_le_general
      cross_le_close := L.cross_le_close
      cross_le_intriguing := L.cross_le_intriguing
      cross_le_close_intriguing := L.cross_le_close_intriguing
      close_pair_in_every_four := L.close_pair_in_every_four
      regions_eq := L.regions_eq }

/-- Convert the canonical circle-coordinate model into the existing geometric
upper certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseCanonicalCircleGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwiseGlobalCircleGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseCanonicalCircleGeometricLollipopUpper

namespace PairwiseCanonicalGeometricLollipopUpper

/-- The close-pair-in-four fact follows from the checked cyclic-direction
pigeonhole theorem. -/
theorem close_pair_in_every_four
    (L : PairwiseCanonicalGeometricLollipopUpper) :
    ∀ t : Finset (Fin L.nNat), t.card = 4 →
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧
        CloseDirection.cyclicClose L.direction i j := by
  intro t ht
  exact (L.direction_order_data_in_every_four t ht).exists_cyclicClose_pair
    (fun i _hi => L.direction_nonneg i)
    (fun i _hi => L.direction_lt_one i)

/-- Convert canonical circle/direction data to the canonical-circle package,
forgetting that the close-pair-in-four fact was derived by Lean. -/
noncomputable def toPairwiseCanonicalCircleGeometricLollipopUpper
    (L : PairwiseCanonicalGeometricLollipopUpper) :
    PairwiseCanonicalCircleGeometricLollipopUpper where
  nNat := L.nNat
  crossings := L.crossings
  regions := L.regions
  close := CloseDirection.cyclicClose L.direction
  close_decidable := by
    classical
    exact inferInstance
  close_symm := CloseDirection.cyclicClose_symm L.direction
  center := L.center
  radius := L.radius
  radius_pos := L.radius_pos
  cross := L.cross
  crossings_le_pairSum := L.crossings_le_pairSum
  cross_le_general := L.cross_le_general
  cross_le_close := L.cross_le_close
  cross_le_intriguing := L.cross_le_intriguing
  cross_le_close_intriguing := L.cross_le_close_intriguing
  close_pair_in_every_four := L.close_pair_in_every_four
  regions_eq := L.regions_eq

/-- Convert canonical circle/direction data into the existing geometric upper
certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseCanonicalGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwiseCanonicalCircleGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseCanonicalGeometricLollipopUpper

namespace PairwiseCanonicalCaseBoundGeometricLollipopUpper

/-- Expand the single canonical pairwise crossing table into the four
pointwise crossing inequalities expected by the canonical geometric package. -/
noncomputable def toPairwiseCanonicalGeometricLollipopUpper
    (L : PairwiseCanonicalCaseBoundGeometricLollipopUpper) :
    PairwiseCanonicalGeometricLollipopUpper := by
  classical
  refine
    { nNat := L.nNat
      crossings := L.crossings
      regions := L.regions
      center := L.center
      radius := L.radius
      radius_pos := L.radius_pos
      direction := L.direction
      direction_nonneg := L.direction_nonneg
      direction_lt_one := L.direction_lt_one
      direction_order_data_in_every_four :=
        L.direction_order_data_in_every_four
      cross := L.cross
      crossings_le_pairSum := L.crossings_le_pairSum
      cross_le_general := ?_
      cross_le_close := ?_
      cross_le_intriguing := ?_
      cross_le_close_intriguing := ?_
      regions_eq := L.regions_eq }
  · intro i j hij
    have h := L.cross_le_case i j hij
    by_cases hc : CloseDirection.cyclicClose L.direction i j
    · by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
      · have h' : L.cross i j ≤ (4 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
      · have h' : L.cross i j ≤ (5 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
    · by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
      · have h' : L.cross i j ≤ (5 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
      · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hc
    have h := L.cross_le_case i j hij
    by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
    · have h' : L.cross i j ≤ (4 : Rat) := by
        simpa [canonicalCrossingCaseBound, hc, hi] using h
      exact le_trans h' (by norm_num)
    · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hi
    have h := L.cross_le_case i j hij
    by_cases hc : CloseDirection.cyclicClose L.direction i j
    · have h' : L.cross i j ≤ (4 : Rat) := by
        simpa [canonicalCrossingCaseBound, hc, hi] using h
      exact le_trans h' (by norm_num)
    · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hc hi
    have h := L.cross_le_case i j hij
    simpa [canonicalCrossingCaseBound, hc, hi] using h

/-- Convert the one-table canonical package into the existing geometric upper
certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseCanonicalCaseBoundGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwiseCanonicalGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseCanonicalCaseBoundGeometricLollipopUpper

namespace PairwiseCanonicalCoordinateGeometricLollipopUpper

/-- Expand the single canonical crossing table into the canonical-circle
package.  The close-pair-in-four input is derived from the unordered
normalized-direction pigeonhole theorem. -/
noncomputable def toPairwiseCanonicalCircleGeometricLollipopUpper
    (L : PairwiseCanonicalCoordinateGeometricLollipopUpper) :
    PairwiseCanonicalCircleGeometricLollipopUpper := by
  classical
  refine
    { nNat := L.nNat
      crossings := L.crossings
      regions := L.regions
      close := CloseDirection.cyclicClose L.direction
      close_decidable := inferInstance
      close_symm := CloseDirection.cyclicClose_symm L.direction
      center := L.center
      radius := L.radius
      radius_pos := L.radius_pos
      cross := L.cross
      crossings_le_pairSum := L.crossings_le_pairSum
      cross_le_general := ?_
      cross_le_close := ?_
      cross_le_intriguing := ?_
      cross_le_close_intriguing := ?_
      close_pair_in_every_four := ?_
      regions_eq := L.regions_eq }
  · intro i j hij
    have h := L.cross_le_case i j hij
    by_cases hc : CloseDirection.cyclicClose L.direction i j
    · by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
      · have h' : L.cross i j ≤ (4 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
      · have h' : L.cross i j ≤ (5 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
    · by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
      · have h' : L.cross i j ≤ (5 : Rat) := by
          simpa [canonicalCrossingCaseBound, hc, hi] using h
        exact le_trans h' (by norm_num)
      · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hc
    have h := L.cross_le_case i j hij
    by_cases hi :
        PaulsenLinearAlgebra.circleIntriguing L.center L.radius i j
    · have h' : L.cross i j ≤ (4 : Rat) := by
        simpa [canonicalCrossingCaseBound, hc, hi] using h
      exact le_trans h' (by norm_num)
    · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hi
    have h := L.cross_le_case i j hij
    by_cases hc : CloseDirection.cyclicClose L.direction i j
    · have h' : L.cross i j ≤ (4 : Rat) := by
        simpa [canonicalCrossingCaseBound, hc, hi] using h
      exact le_trans h' (by norm_num)
    · simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro i j hij hc hi
    have h := L.cross_le_case i j hij
    simpa [canonicalCrossingCaseBound, hc, hi] using h
  · intro t ht
    exact CloseDirection.exists_cyclicClose_pair_of_card_four
      L.direction ht
      (fun i _hi => L.direction_nonneg i)
      (fun i _hi => L.direction_lt_one i)

/-- Convert the coordinate package into the existing geometric upper
certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseCanonicalCoordinateGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwiseCanonicalCircleGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseCanonicalCoordinateGeometricLollipopUpper

namespace PairwiseCanonicalExactCoordinateGeometricLollipopUpper

/-- Convert exact pairwise-count coordinate data to the previous coordinate
package by setting the total crossing count to the pair sum. -/
noncomputable def toPairwiseCanonicalCoordinateGeometricLollipopUpper
    (L : PairwiseCanonicalExactCoordinateGeometricLollipopUpper) :
    PairwiseCanonicalCoordinateGeometricLollipopUpper where
  nNat := L.nNat
  crossings := pairSum L.nNat L.cross
  regions := L.regions
  center := L.center
  radius := L.radius
  radius_pos := L.radius_pos
  direction := L.direction
  direction_nonneg := L.direction_nonneg
  direction_lt_one := L.direction_lt_one
  cross := L.cross
  crossings_le_pairSum := le_rfl
  cross_le_case := L.cross_le_case
  regions_eq := L.regions_eq_pairSum

/-- Convert exact pairwise-count coordinate data into the existing geometric
upper certificate. -/
noncomputable def toPairwiseGeometricLollipopUpper
    (L : PairwiseCanonicalExactCoordinateGeometricLollipopUpper) :
    PairwiseGeometricLollipopUpper :=
  L.toPairwiseCanonicalCoordinateGeometricLollipopUpper.toPairwiseGeometricLollipopUpper

end PairwiseCanonicalExactCoordinateGeometricLollipopUpper

end TheoremOneEndToEnd
end Lollipop

/-!
Incremental region-count algebra for the manuscript-facing Theorem 1 layer.

This file isolates the purely finite algebra behind the usual planar-region
recurrence: start with one region, insert the lollipops one at a time, and add
`added k + 1` regions at step `k`.  The theorem below proves that this implies
the final equation `regions = total crossings + n + 1` once the incremental
crossing contributions sum to the stated total.
-/

namespace Lollipop
namespace TheoremOneManuscript

open BigOperators

/-- The crossing contribution against all earlier indices for a fixed inserted
index `j`. -/
def previousPairSum
    {n : Nat} (cross : Fin n → Fin n → Rat) (j : Fin n) : Rat :=
  ∑ i : Fin n, if i < j then cross i j else 0

/-- The previous-pair contribution written as a natural-indexed sequence,
with value `0` outside `0, ..., n - 1`. -/
def previousPairAdded
    {n : Nat} (cross : Fin n → Fin n → Rat) (k : Nat) : Rat :=
  if h : k < n then previousPairSum cross ⟨k, h⟩ else 0

/-- Summing previous-pair contributions over insertion indices is the same as
summing over unordered increasing pairs. -/
theorem pairSum_eq_sum_previousPairSum
    (n : Nat) (cross : Fin n → Fin n → Rat) :
    pairSum n cross = ∑ j : Fin n, previousPairSum cross j := by
  classical
  unfold pairSum previousPairSum
  let fibers : Fin n → Finset (Fin n) :=
    fun j => (Finset.univ.filter fun i : Fin n => i < j)
  have hprod :
      (∑ p ∈ pairFinset n, cross p.1 p.2) =
        ∑ j ∈ (Finset.univ : Finset (Fin n)),
          ∑ i ∈ fibers j, cross i j := by
    refine Finset.sum_finset_product_right
      (r := pairFinset n) (s := (Finset.univ : Finset (Fin n)))
      (t := fibers) ?_
    intro p
    simp [pairFinset, fibers]
  calc
    (∑ p ∈ pairFinset n, cross p.1 p.2)
        = ∑ j ∈ (Finset.univ : Finset (Fin n)),
            ∑ i ∈ fibers j, cross i j := hprod
    _ = ∑ j : Fin n, ∑ i : Fin n,
            if i < j then cross i j else 0 := by
          simp [fibers, Finset.sum_filter]

/-- The natural-indexed previous-pair sequence sums to `pairSum`. -/
theorem sum_range_previousPairAdded_eq_pairSum
    {n : Nat} (cross : Fin n → Fin n → Rat) :
    (∑ k ∈ Finset.range n, previousPairAdded cross k) = pairSum n cross := by
  rw [pairSum_eq_sum_previousPairSum n cross]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [previousPairAdded]

/-- Region-increment data where the crossing contribution at step `k` is the
canonical sum over previous pairs `i < k`. -/
structure OrderedIncrementalPairRegionData
    (n : Nat) (target : Rat) (cross : Fin n → Fin n → Rat) where
  partialRegions : Nat → Rat
  partialRegions_zero : partialRegions 0 = 1
  partialRegions_step :
    ∀ k : Nat, k < n →
      partialRegions (k + 1) =
        partialRegions k + previousPairAdded cross k + 1
  partialRegions_final : partialRegions n = target

/-- One local insertion step in the ordered previous-pair region recurrence.
This is the per-step certificate that a first-principles construction can
prove independently before Lean assembles the full recurrence. -/
structure OrderedIncrementStepData
    (n : Nat) (partialRegions : Nat → Rat)
    (cross : Fin n → Fin n → Rat) (k : Nat) (hk : k < n) where
  step_eq :
    partialRegions (k + 1) =
      partialRegions k + previousPairAdded cross k + 1

/-- Ordered region-increment data supplied as one local certificate for each
insertion step. -/
structure StepwiseOrderedIncrementalPairRegionData
    (n : Nat) (target : Rat) (cross : Fin n → Fin n → Rat) where
  partialRegions : Nat → Rat
  partialRegions_zero : partialRegions 0 = 1
  step :
    ∀ k : Nat, ∀ hk : k < n,
      OrderedIncrementStepData n partialRegions cross k hk
  partialRegions_final : partialRegions n = target

end TheoremOneManuscript
end Lollipop

/-!
Primitive coordinate records for lollipop geometry.

This file names the geometric objects that the remaining Euclidean part of
the manuscript must construct.  It deliberately does not assert a crossing
count theorem for these sets from first principles.  Instead, it gives a
mathlib-style coordinate model for a lollipop as a circle plus a ray, then
packages the exact pairwise crossing table and incremental region data as the
remaining primitive geometric certificate.  Lean proves that such primitive
records imply the canonical upper-data interface used by Theorem 1.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

universe u

abbrev R2 := TheoremOneEndToEnd.PaulsenLinearAlgebra.R2

/-- The coordinate circle with center `center` and radius `radius`, written
using the squared-distance model already used in Paulsen's formalized
appendix. -/
def circleSet (center : R2) (radius : ℝ) : Set R2 :=
  {p | TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2 p center = radius ^ 2}

/-- The half-line starting at `anchor` in direction `direction`. -/
def raySet (anchor direction : R2) : Set R2 :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ p = anchor + t • direction}

/-- A coordinate lollipop: a circle together with a ray attached at an anchor
point on the circle, plus the normalized stem direction used by the close-pair
theorem.  The separate predicate `EuclideanLollipop.IsRadialOutward` records
the stronger manuscript condition that the ray points radially outward. -/
structure EuclideanLollipop where
  center : R2
  radius : ℝ
  radius_pos : 0 < radius
  anchor : R2
  rayDirection : R2
  rayDirection_ne_zero : rayDirection ≠ 0
  anchor_on_circle : anchor ∈ circleSet center radius
  normalizedDirection : ℝ
  normalizedDirection_nonneg : 0 ≤ normalizedDirection
  normalizedDirection_lt_one : normalizedDirection < 1

namespace EuclideanLollipop

/-- The point set of a coordinate lollipop. -/
def carrier (L : EuclideanLollipop) : Set R2 :=
  circleSet L.center L.radius ∪ raySet L.anchor L.rayDirection

/-- The circle part is contained in the lollipop carrier. -/
theorem circle_subset_carrier (L : EuclideanLollipop) :
    circleSet L.center L.radius ⊆ L.carrier := by
  intro p hp
  exact Or.inl hp

end EuclideanLollipop

/-- The set of intersection points between two coordinate lollipop carriers. -/
def pairIntersectionSet (L M : EuclideanLollipop) : Set R2 :=
  L.carrier ∩ M.carrier

/-- A finite coordinate lollipop arrangement. -/
structure EuclideanLollipopArrangement (n : Nat) where
  lollipop : Fin n → EuclideanLollipop

namespace EuclideanLollipopArrangement

/-- The point set of the `i`-th lollipop in an arrangement. -/
def carrier {n : Nat} (A : EuclideanLollipopArrangement n) (i : Fin n) :
    Set R2 :=
  (A.lollipop i).carrier

/-- The carrier-intersection set for a pair of lollipops in an arrangement. -/
def pairIntersectionSet {n : Nat}
    (A : EuclideanLollipopArrangement n) (i j : Fin n) : Set R2 :=
  PrimitiveGeometry.pairIntersectionSet (A.lollipop i) (A.lollipop j)

/-- Extract circle centers from a coordinate lollipop arrangement. -/
def center {n : Nat} (A : EuclideanLollipopArrangement n) (i : Fin n) : R2 :=
  (A.lollipop i).center

/-- Extract radii from a coordinate lollipop arrangement. -/
def radius {n : Nat} (A : EuclideanLollipopArrangement n) (i : Fin n) : ℝ :=
  (A.lollipop i).radius

/-- Extract normalized stem directions from a coordinate lollipop arrangement. -/
def normalizedDirection {n : Nat}
    (A : EuclideanLollipopArrangement n) (i : Fin n) : ℝ :=
  (A.lollipop i).normalizedDirection

theorem radius_pos {n : Nat} (A : EuclideanLollipopArrangement n)
    (i : Fin n) :
    0 < A.radius i :=
  (A.lollipop i).radius_pos

theorem normalizedDirection_nonneg {n : Nat}
    (A : EuclideanLollipopArrangement n) (i : Fin n) :
    0 ≤ A.normalizedDirection i :=
  (A.lollipop i).normalizedDirection_nonneg

theorem normalizedDirection_lt_one {n : Nat}
    (A : EuclideanLollipopArrangement n) (i : Fin n) :
    A.normalizedDirection i < 1 :=
  (A.lollipop i).normalizedDirection_lt_one

end EuclideanLollipopArrangement

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
Coordinate constructors for lollipops/qoppas.

The OEIS/Karlsson data list lollipops either by center or by anchor together
with a radius and a bearing angle.  This file formalizes those two
constructors for the primitive lollipop model.  The only trigonometry needed
is the mathlib identity `cos^2 + sin^2 = 1`, which proves that the anchor
lies on the specified circle.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- A point/vector in the primitive coordinate plane. -/
def point2 (x y : ℝ) : R2
  | 0 => x
  | 1 => y

@[simp] theorem point2_zero (x y : ℝ) :
    point2 x y 0 = x := rfl

@[simp] theorem point2_one (x y : ℝ) :
    point2 x y 1 = y := rfl

/-- Unit direction vector with bearing angle `theta`. -/
noncomputable def angleDirection (theta : ℝ) : R2 :=
  point2 (Real.cos theta) (Real.sin theta)

@[simp] theorem angleDirection_zero (theta : ℝ) :
    angleDirection theta 0 = Real.cos theta := rfl

@[simp] theorem angleDirection_one (theta : ℝ) :
    angleDirection theta 1 = Real.sin theta := rfl

/-- A bearing direction has squared norm `1`. -/
theorem normSq2_angleDirection (theta : ℝ) :
    normSq2 (angleDirection theta) = 1 := by
  unfold normSq2 dot2 angleDirection point2
  nlinarith [Real.cos_sq_add_sin_sq theta]

/-- A bearing direction is nonzero. -/
theorem angleDirection_ne_zero (theta : ℝ) :
    angleDirection theta ≠ 0 := by
  intro hzero
  have hnorm := normSq2_angleDirection theta
  rw [hzero] at hnorm
  norm_num [normSq2, dot2] at hnorm

/-- If the anchor is `center + radius * direction(theta)`, then it lies on
the circle of radius `radius` around `center`. -/
theorem center_plus_radius_direction_mem_circleSet
    (center : R2) (radius theta : ℝ) :
    center + radius • angleDirection theta ∈ circleSet center radius := by
  unfold circleSet distSq2 normSq2 dot2 angleDirection point2
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  nlinarith [Real.cos_sq_add_sin_sq theta]

/-- If the center is `anchor - radius * direction(theta)`, then the anchor
lies on that circle. -/
theorem anchor_mem_circleSet_anchor_minus_radius_direction
    (anchor : R2) (radius theta : ℝ) :
    anchor ∈ circleSet (anchor - radius • angleDirection theta) radius := by
  unfold circleSet distSq2 normSq2 dot2 angleDirection point2
  simp [Pi.sub_apply, Pi.smul_apply]
  nlinarith [Real.cos_sq_add_sin_sq theta]

namespace EuclideanLollipop

/-- Constructor matching `Qoppa.from_center(center, radius, theta)`: the
anchor is `center + radius * (cos theta, sin theta)`, and the ray points in
that bearing direction. -/
noncomputable def fromCenter
    (center : R2) (radius theta normalizedDirection : ℝ)
    (hradius : 0 < radius)
    (hdir_nonneg : 0 ≤ normalizedDirection)
    (hdir_lt_one : normalizedDirection < 1) :
    EuclideanLollipop where
  center := center
  radius := radius
  radius_pos := hradius
  anchor := center + radius • angleDirection theta
  rayDirection := angleDirection theta
  rayDirection_ne_zero := angleDirection_ne_zero theta
  anchor_on_circle :=
    center_plus_radius_direction_mem_circleSet center radius theta
  normalizedDirection := normalizedDirection
  normalizedDirection_nonneg := hdir_nonneg
  normalizedDirection_lt_one := hdir_lt_one

/-- Constructor matching `Qoppa.from_anchor(anchor, radius, theta)`: the
center is `anchor - radius * (cos theta, sin theta)`, and the ray points in
that bearing direction. -/
noncomputable def fromAnchor
    (anchor : R2) (radius theta normalizedDirection : ℝ)
    (hradius : 0 < radius)
    (hdir_nonneg : 0 ≤ normalizedDirection)
    (hdir_lt_one : normalizedDirection < 1) :
    EuclideanLollipop where
  center := anchor - radius • angleDirection theta
  radius := radius
  radius_pos := hradius
  anchor := anchor
  rayDirection := angleDirection theta
  rayDirection_ne_zero := angleDirection_ne_zero theta
  anchor_on_circle :=
    anchor_mem_circleSet_anchor_minus_radius_direction anchor radius theta
  normalizedDirection := normalizedDirection
  normalizedDirection_nonneg := hdir_nonneg
  normalizedDirection_lt_one := hdir_lt_one

end EuclideanLollipop

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
Direction-to-dot-product bridge.

The close-direction input in the manuscript is recorded as a normalized
cyclic-angle relation.  The geometric route certificates, however, consume
coordinate inequalities involving dot products of bearing vectors.  This file
formalizes the elementary trigonometric bridge between those two languages.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd
open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- Dot product of two unit bearing vectors is the cosine of the angle
difference. -/
theorem dot2_angleDirection_angleDirection (a b : ℝ) :
    dot2 (angleDirection a) (angleDirection b) = Real.cos (a - b) := by
  unfold dot2 angleDirection point2
  rw [Real.cos_sub]

/-- Specialization of the dot-product formula to normalized directions, where
`a` and `b` represent turns on `R/Z`. -/
theorem dot2_angleDirection_two_pi (a b : ℝ) :
    dot2 (angleDirection (2 * Real.pi * a))
      (angleDirection (2 * Real.pi * b)) =
        Real.cos (2 * Real.pi * (a - b)) := by
  rw [dot2_angleDirection_angleDirection]
  congr 1
  ring

/-- Cosine is nonnegative when a real number is either within one quarter turn
of zero or within one quarter turn of a full turn. -/
theorem cos_two_pi_mul_nonneg_of_abs_le_quarter_or_three_quarters_le_abs
    {d : ℝ} (hdlt : |d| < 1)
    (hclose : |d| ≤ (1 / 4 : ℝ) ∨ (3 / 4 : ℝ) ≤ |d|) :
    0 ≤ Real.cos (2 * Real.pi * d) := by
  rcases hclose with hquarter | hwrap
  · have hd_bounds : -(1 / 4 : ℝ) ≤ d ∧ d ≤ (1 / 4 : ℝ) :=
      abs_le.mp hquarter
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos],
      by nlinarith [Real.pi_pos]⟩
  · have hcos_abs :
        Real.cos (2 * Real.pi * d) =
          Real.cos (2 * Real.pi * |d|) := by
      by_cases hd_nonneg : 0 ≤ d
      · rw [abs_of_nonneg hd_nonneg]
      · have hd_nonpos : d ≤ 0 := le_of_not_ge hd_nonneg
        rw [abs_of_nonpos hd_nonpos]
        rw [show 2 * Real.pi * -d = -(2 * Real.pi * d) by ring]
        rw [Real.cos_neg]
    have hcos_wrap :
        Real.cos (2 * Real.pi * |d|) =
          Real.cos (2 * Real.pi * (1 - |d|)) := by
      rw [← Real.cos_two_pi_sub (2 * Real.pi * |d|)]
      congr 1
      ring
    have hwrap_bounds :
        0 ≤ 1 - |d| ∧ 1 - |d| ≤ (1 / 4 : ℝ) := by
      exact ⟨by linarith [le_of_lt hdlt], by linarith⟩
    rw [hcos_abs, hcos_wrap]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos],
      by nlinarith [Real.pi_pos]⟩

/-- The cyclic-close predicate on normalized directions implies nonnegative
cosine of the corresponding angular difference, provided both directions lie
in one fundamental interval. -/
theorem cos_two_pi_mul_sub_nonneg_of_cyclicClosePair
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hclose : CloseDirection.cyclicClosePair a b) :
    0 ≤ Real.cos (2 * Real.pi * (a - b)) := by
  have hdlt : |a - b| < 1 := by
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact
    cos_two_pi_mul_nonneg_of_abs_le_quarter_or_three_quarters_le_abs
      (d := a - b) hdlt (by
        simpa [CloseDirection.cyclicClosePair] using hclose)

/-- A cyclic-close pair of normalized directions has nonnegative dot product
between the associated bearing vectors. -/
theorem dot2_angleDirection_two_pi_nonneg_of_cyclicClosePair
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hclose : CloseDirection.cyclicClosePair a b) :
    0 ≤ dot2 (angleDirection (2 * Real.pi * a))
      (angleDirection (2 * Real.pi * b)) := by
  rw [dot2_angleDirection_two_pi]
  exact cos_two_pi_mul_sub_nonneg_of_cyclicClosePair
    ha0 ha1 hb0 hb1 hclose

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
Compatibility between stored ray directions and normalized directions.

`EuclideanLollipop` deliberately keeps the actual ray vector and the
normalized angle used by the close-pair pigeonhole as separate fields.  This
file names the compatibility condition needed to use close-pair angle data in
coordinate route certificates.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd
open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- A lollipop's stored ray vector is the bearing vector determined by its
normalized direction. -/
def EuclideanLollipop.HasNormalizedBearing
    (L : EuclideanLollipop) : Prop :=
  L.rayDirection = angleDirection (2 * Real.pi * L.normalizedDirection)

namespace EuclideanLollipop

/-- Under normalized-bearing compatibility, a cyclic-close pair has
nonnegative dot product between the actual stored ray directions. -/
theorem dot2_rayDirection_nonneg_of_cyclicClosePair
    {L M : EuclideanLollipop}
    (hL : L.HasNormalizedBearing)
    (hM : M.HasNormalizedBearing)
    (hclose :
      CloseDirection.cyclicClosePair L.normalizedDirection
        M.normalizedDirection) :
    0 ≤ dot2 L.rayDirection M.rayDirection := by
  rw [hL, hM]
  exact dot2_angleDirection_two_pi_nonneg_of_cyclicClosePair
    L.normalizedDirection_nonneg L.normalizedDirection_lt_one
    M.normalizedDirection_nonneg M.normalizedDirection_lt_one hclose

end EuclideanLollipop

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
Bridge from primitive coordinate circles to mathlib Euclidean spheres.

The primitive lollipop layer records points as `Fin 2 -> ℝ` because Paulsen's
linear-algebra appendix uses explicit coordinates.  Mathlib's Euclidean
line/sphere theorems use the `L^2` product space `EuclideanSpace ℝ (Fin 2)`.
This file connects the two views by the canonical `WithLp.toLp 2` wrapper and
proves that the primitive squared-distance circle is exactly the preimage of a
mathlib Euclidean sphere.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry

open TheoremOneEndToEnd.PaulsenLinearAlgebra

/-- The same coordinate plane as `R2`, equipped with mathlib's `L^2`
inner-product norm. -/
abbrev EuclideanR2 : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- View the primitive coordinate plane as mathlib's Euclidean plane. -/
def toEuclideanR2 (x : R2) : EuclideanR2 :=
  WithLp.toLp 2 x

/-- The lift from primitive coordinates to `EuclideanSpace` is injective. -/
theorem toEuclideanR2_injective : Function.Injective toEuclideanR2 := by
  intro x y hxy
  exact WithLp.toLp_injective 2 hxy

@[simp]
theorem toEuclideanR2_apply (x : R2) (i : Fin 2) :
    toEuclideanR2 x i = x i :=
  rfl

@[simp]
theorem toEuclideanR2_add (x y : R2) :
    toEuclideanR2 (x + y) = toEuclideanR2 x + toEuclideanR2 y := by
  ext i
  rfl

@[simp]
theorem toEuclideanR2_smul (t : ℝ) (x : R2) :
    toEuclideanR2 (t • x) = t • toEuclideanR2 x := by
  ext i
  rfl

@[simp]
theorem toEuclideanR2_sub (x y : R2) :
    toEuclideanR2 (x - y) = toEuclideanR2 x - toEuclideanR2 y := by
  ext i
  rfl

/-- The explicit squared distance used in Paulsen's coordinate calculations is
the squared `L^2` distance after lifting to `EuclideanSpace`. -/
theorem distSq2_eq_euclidean_dist_sq (x y : R2) :
    distSq2 x y = dist (toEuclideanR2 x) (toEuclideanR2 y) ^ 2 := by
  calc
    distSq2 x y =
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
          unfold distSq2 normSq2 dot2
          simp [Pi.sub_apply]
          ring
    _ = ∑ i : Fin 2, dist (toEuclideanR2 x i) (toEuclideanR2 y i) ^ 2 := by
          simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    _ = dist (toEuclideanR2 x) (toEuclideanR2 y) ^ 2 := by
          exact (EuclideanSpace.dist_sq_eq (toEuclideanR2 x) (toEuclideanR2 y)).symm

/-- The mathlib Euclidean sphere corresponding to a primitive coordinate
circle. -/
def euclideanSphere (center : R2) (radius : ℝ) :
    EuclideanGeometry.Sphere EuclideanR2 where
  center := toEuclideanR2 center
  radius := radius

/-- Membership in the primitive squared-coordinate circle is exactly
membership in the corresponding mathlib Euclidean sphere, for nonnegative
radii. -/
theorem mem_circleSet_iff_mem_euclideanSphere
    {p center : R2} {radius : ℝ} (hradius : 0 ≤ radius) :
    p ∈ circleSet center radius ↔
      toEuclideanR2 p ∈ euclideanSphere center radius := by
  unfold circleSet euclideanSphere
  rw [EuclideanGeometry.mem_sphere]
  constructor
  · intro hp
    have hsq :
        dist (toEuclideanR2 p) (toEuclideanR2 center) ^ 2 = radius ^ 2 := by
      rw [← distSq2_eq_euclidean_dist_sq]
      exact hp
    exact (sq_eq_sq₀ dist_nonneg hradius).1 hsq
  · intro hp
    have hp' : dist (toEuclideanR2 p) (toEuclideanR2 center) = radius := by
      simpa using hp
    show distSq2 p center = radius ^ 2
    rw [distSq2_eq_euclidean_dist_sq, hp']

/-- The primitive ray, lifted to mathlib's Euclidean plane. -/
def euclideanRaySet (anchor direction : R2) : Set EuclideanR2 :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ p = toEuclideanR2 anchor + t • toEuclideanR2 direction}

/-- Membership in a primitive ray is exactly membership in the corresponding
lifted Euclidean ray. -/
theorem mem_raySet_iff_mem_euclideanRaySet {p anchor direction : R2} :
    p ∈ raySet anchor direction ↔
      toEuclideanR2 p ∈ euclideanRaySet anchor direction := by
  unfold raySet euclideanRaySet
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    apply WithLp.toLp_injective 2
    simpa [toEuclideanR2] using hp

/-- The supporting affine line of a lifted lollipop ray. -/
noncomputable def euclideanRayLine (L : EuclideanLollipop) :
    AffineSubspace ℝ EuclideanR2 :=
  line[ℝ, toEuclideanR2 L.anchor,
    toEuclideanR2 L.rayDirection +ᵥ toEuclideanR2 L.anchor]

/-- The lifted anchor lies on its ray's supporting affine line. -/
theorem anchor_mem_euclideanRayLine (L : EuclideanLollipop) :
    toEuclideanR2 L.anchor ∈ euclideanRayLine L := by
  unfold euclideanRayLine
  exact left_mem_affineSpan_pair ℝ _ _

/-- The direction of the supporting affine line of a lifted ray. -/
theorem euclideanRayLine_direction (L : EuclideanLollipop) :
    (euclideanRayLine L).direction =
      ℝ ∙ toEuclideanR2 L.rayDirection := by
  unfold euclideanRayLine
  rw [direction_affineSpan, vectorSpan_pair_rev]
  simp [vsub_eq_sub, vadd_eq_add]

/-- The supporting-line definition agrees with the `mk'` line used by
mathlib's line/sphere intersection theorem. -/
theorem euclideanRayLine_eq_mk' (L : EuclideanLollipop) :
    euclideanRayLine L =
      AffineSubspace.mk' (toEuclideanR2 L.anchor)
        (ℝ ∙ toEuclideanR2 L.rayDirection) := by
  have hmk :
      AffineSubspace.mk' (toEuclideanR2 L.anchor)
          (euclideanRayLine L).direction =
        euclideanRayLine L :=
    AffineSubspace.mk'_eq (anchor_mem_euclideanRayLine L)
  rw [← hmk, euclideanRayLine_direction]

/-- The lifted carrier of a primitive lollipop. -/
def euclideanCarrier (L : EuclideanLollipop) : Set EuclideanR2 :=
  (euclideanSphere L.center L.radius : Set EuclideanR2) ∪
    euclideanRaySet L.anchor L.rayDirection

/-- Lifted intersection set of two primitive lollipop carriers. -/
def euclideanPairIntersectionSet (L M : EuclideanLollipop) : Set EuclideanR2 :=
  euclideanCarrier L ∩ euclideanCarrier M

/-- Lifted circle-circle component of a carrier intersection. -/
def euclideanCircleCircleSet (L M : EuclideanLollipop) : Set EuclideanR2 :=
  (euclideanSphere L.center L.radius : Set EuclideanR2) ∩
    (euclideanSphere M.center M.radius : Set EuclideanR2)

/-- Lifted circle-ray component of a carrier intersection. -/
def euclideanCircleRaySet (L M : EuclideanLollipop) : Set EuclideanR2 :=
  (euclideanSphere L.center L.radius : Set EuclideanR2) ∩
    euclideanRaySet M.anchor M.rayDirection

/-- Lifted ray-circle component of a carrier intersection. -/
def euclideanRayCircleSet (L M : EuclideanLollipop) : Set EuclideanR2 :=
  euclideanRaySet L.anchor L.rayDirection ∩
    (euclideanSphere M.center M.radius : Set EuclideanR2)

/-- Lifted ray-ray component of a carrier intersection. -/
def euclideanRayRaySet (L M : EuclideanLollipop) : Set EuclideanR2 :=
  euclideanRaySet L.anchor L.rayDirection ∩
    euclideanRaySet M.anchor M.rayDirection

/-- If the distance between two circle centers is greater than the sum of the
radii, their lifted circle-circle component is empty. -/
theorem euclideanCircleCircleSet_empty_of_radius_add_lt_dist
    {L M : EuclideanLollipop}
    (hfar :
      L.radius + M.radius <
        dist (toEuclideanR2 L.center) (toEuclideanR2 M.center)) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  intro p hp
  have hpL :
      dist p (toEuclideanR2 L.center) = L.radius :=
    EuclideanGeometry.mem_sphere.1 hp.1
  have hpM :
      dist p (toEuclideanR2 M.center) = M.radius :=
    EuclideanGeometry.mem_sphere.1 hp.2
  have htri :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ≤
        dist (toEuclideanR2 L.center) p +
          dist p (toEuclideanR2 M.center) :=
    dist_triangle _ _ _
  rw [dist_comm (toEuclideanR2 L.center) p, hpL, hpM] at htri
  linarith

/-- Squared-coordinate version of the far-apart circle emptiness criterion. -/
theorem euclideanCircleCircleSet_empty_of_radius_add_sq_lt_distSq2
    {L M : EuclideanLollipop}
    (hfar :
      (L.radius + M.radius) ^ 2 < distSq2 L.center M.center) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  have hsum_nonneg : 0 ≤ L.radius + M.radius :=
    add_nonneg L.radius_pos.le M.radius_pos.le
  have hfar_euclidean :
      (L.radius + M.radius) ^ 2 <
        dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 := by
    rwa [distSq2_eq_euclidean_dist_sq] at hfar
  have hdist :
      L.radius + M.radius <
        dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) := by
    exact (sq_lt_sq₀ hsum_nonneg dist_nonneg).1 hfar_euclidean
  exact euclideanCircleCircleSet_empty_of_radius_add_lt_dist hdist

/-- If one circle lies strictly inside the other, with center distance plus
the smaller radius less than the larger radius, then the lifted circle-circle
component is empty. -/
theorem euclideanCircleCircleSet_empty_of_dist_add_left_radius_lt_right_radius
    {L M : EuclideanLollipop}
    (hcontained :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) + L.radius <
        M.radius) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  intro p hp
  have hpL :
      dist p (toEuclideanR2 L.center) = L.radius :=
    EuclideanGeometry.mem_sphere.1 hp.1
  have hpM :
      dist p (toEuclideanR2 M.center) = M.radius :=
    EuclideanGeometry.mem_sphere.1 hp.2
  have htri :
      dist p (toEuclideanR2 M.center) ≤
        dist p (toEuclideanR2 L.center) +
          dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) :=
    dist_triangle _ _ _
  rw [hpL, hpM] at htri
  linarith

/-- Symmetric strictly-contained circle emptiness criterion. -/
theorem euclideanCircleCircleSet_empty_of_dist_add_right_radius_lt_left_radius
    {L M : EuclideanLollipop}
    (hcontained :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) + M.radius <
        L.radius) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  intro p hp
  have hempty :
      ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet M L :=
    euclideanCircleCircleSet_empty_of_dist_add_left_radius_lt_right_radius
      (L := M) (M := L) (by
        rw [dist_comm]
        exact hcontained)
  exact hempty p ⟨hp.2, hp.1⟩

/-- Squared-coordinate strictly-contained criterion with `L` inside `M`. -/
theorem euclideanCircleCircleSet_empty_of_distSq2_lt_right_sub_left_radius_sq
    {L M : EuclideanLollipop}
    (hradius : L.radius < M.radius)
    (hcontained :
      distSq2 L.center M.center < (M.radius - L.radius) ^ 2) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  have hdiff_nonneg : 0 ≤ M.radius - L.radius := by
    linarith
  have hdist_sq :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 <
        (M.radius - L.radius) ^ 2 := by
    simpa [distSq2_eq_euclidean_dist_sq] using hcontained
  have hdist :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) <
        M.radius - L.radius := by
    exact (sq_lt_sq₀ dist_nonneg hdiff_nonneg).1 hdist_sq
  exact
    euclideanCircleCircleSet_empty_of_dist_add_left_radius_lt_right_radius
      (by linarith)

/-- Squared-coordinate strictly-contained criterion with `M` inside `L`. -/
theorem euclideanCircleCircleSet_empty_of_distSq2_lt_left_sub_right_radius_sq
    {L M : EuclideanLollipop}
    (hradius : M.radius < L.radius)
    (hcontained :
      distSq2 L.center M.center < (L.radius - M.radius) ^ 2) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  have hdiff_nonneg : 0 ≤ L.radius - M.radius := by
    linarith
  have hdist_sq :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 <
        (L.radius - M.radius) ^ 2 := by
    simpa [distSq2_eq_euclidean_dist_sq] using hcontained
  have hdist :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) <
        L.radius - M.radius := by
    exact (sq_lt_sq₀ dist_nonneg hdiff_nonneg).1 hdist_sq
  exact
    euclideanCircleCircleSet_empty_of_dist_add_right_radius_lt_left_radius
      (by linarith)

/-- A concrete certificate that the two primitive circles do not meet.  The
squared constructors match the coordinate inequalities used elsewhere in the
formalization. -/
inductive CircleCircleNoMeetData (L M : EuclideanLollipop) : Type where
  | farApart :
      L.radius + M.radius <
        dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) →
      CircleCircleNoMeetData L M
  | farApartSq :
      (L.radius + M.radius) ^ 2 < distSq2 L.center M.center →
      CircleCircleNoMeetData L M
  | leftInside :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) + L.radius <
        M.radius →
      CircleCircleNoMeetData L M
  | rightInside :
      dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) + M.radius <
        L.radius →
      CircleCircleNoMeetData L M
  | leftInsideSq :
      L.radius < M.radius →
      distSq2 L.center M.center < (M.radius - L.radius) ^ 2 →
      CircleCircleNoMeetData L M
  | rightInsideSq :
      M.radius < L.radius →
      distSq2 L.center M.center < (L.radius - M.radius) ^ 2 →
      CircleCircleNoMeetData L M

namespace CircleCircleNoMeetData

/-- A no-meet circle certificate proves that the lifted circle-circle component
is empty. -/
theorem empty {L M : EuclideanLollipop}
    (D : CircleCircleNoMeetData L M) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleCircleSet L M := by
  cases D with
  | farApart hfar =>
      exact euclideanCircleCircleSet_empty_of_radius_add_lt_dist hfar
  | farApartSq hfar =>
      exact euclideanCircleCircleSet_empty_of_radius_add_sq_lt_distSq2 hfar
  | leftInside hcontained =>
      exact
        euclideanCircleCircleSet_empty_of_dist_add_left_radius_lt_right_radius
          hcontained
  | rightInside hcontained =>
      exact
        euclideanCircleCircleSet_empty_of_dist_add_right_radius_lt_left_radius
          hcontained
  | leftInsideSq hradius hcontained =>
      exact
        euclideanCircleCircleSet_empty_of_distSq2_lt_right_sub_left_radius_sq
          hradius hcontained
  | rightInsideSq hradius hcontained =>
      exact
        euclideanCircleCircleSet_empty_of_distSq2_lt_left_sub_right_radius_sq
          hradius hcontained

/-- A no-meet certificate is one formal branch of Paulsen's intriguing-circle
relation. -/
theorem circleIntriguingPair
    {L M : EuclideanLollipop}
    (D : CircleCircleNoMeetData L M) :
    TheoremOneEndToEnd.PaulsenLinearAlgebra.circleIntriguingPair
      L.radius M.radius L.center M.center := by
  unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.circleIntriguingPair
    TheoremOneEndToEnd.PaulsenLinearAlgebra.circleObtuseCondition
  intro hobtuse
  cases D with
  | farApart hfar =>
      have hsum_nonneg : 0 ≤ L.radius + M.radius :=
        add_nonneg L.radius_pos.le M.radius_pos.le
      have hdist_nonneg :
          0 ≤ dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) :=
        dist_nonneg
      have hfar_sq :
          (L.radius + M.radius) ^ 2 <
            dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 :=
        (sq_lt_sq₀ hsum_nonneg hdist_nonneg).2 hfar
      have hdistSq :
          distSq2 L.center M.center =
            dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 :=
        distSq2_eq_euclidean_dist_sq L.center M.center
      linarith
  | farApartSq hfar =>
      linarith
  | leftInside hcontained =>
      have hdiff_pos : 0 < M.radius - L.radius := by
        have hnonneg :
            0 ≤ dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) :=
          dist_nonneg
        linarith
      have hdist :
          dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) <
            M.radius - L.radius := by
        linarith
      have hdist_sq :
          dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 <
            (M.radius - L.radius) ^ 2 :=
        (sq_lt_sq₀ dist_nonneg hdiff_pos.le).2 hdist
      have hdistSq :
          distSq2 L.center M.center =
            dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 :=
        distSq2_eq_euclidean_dist_sq L.center M.center
      have hdiff_sq_lt :
          (M.radius - L.radius) ^ 2 < L.radius ^ 2 + M.radius ^ 2 := by
        nlinarith [L.radius_pos, M.radius_pos]
      linarith
  | rightInside hcontained =>
      have hdiff_pos : 0 < L.radius - M.radius := by
        have hnonneg :
            0 ≤ dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) :=
          dist_nonneg
        linarith
      have hdist :
          dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) <
            L.radius - M.radius := by
        linarith
      have hdist_sq :
          dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 <
            (L.radius - M.radius) ^ 2 :=
        (sq_lt_sq₀ dist_nonneg hdiff_pos.le).2 hdist
      have hdistSq :
          distSq2 L.center M.center =
            dist (toEuclideanR2 L.center) (toEuclideanR2 M.center) ^ 2 :=
        distSq2_eq_euclidean_dist_sq L.center M.center
      have hdiff_sq_lt :
          (L.radius - M.radius) ^ 2 < L.radius ^ 2 + M.radius ^ 2 := by
        nlinarith [L.radius_pos, M.radius_pos]
      linarith
  | leftInsideSq _hradius hcontained =>
      have hdiff_sq_lt :
          (M.radius - L.radius) ^ 2 < L.radius ^ 2 + M.radius ^ 2 := by
        nlinarith [L.radius_pos, M.radius_pos]
      linarith
  | rightInsideSq _hradius hcontained =>
      have hdiff_sq_lt :
          (L.radius - M.radius) ^ 2 < L.radius ^ 2 + M.radius ^ 2 := by
        nlinarith [L.radius_pos, M.radius_pos]
      linarith

end CircleCircleNoMeetData

/-- The primitive carrier is exactly the preimage of the lifted Euclidean
carrier. -/
theorem carrier_eq_preimage_euclideanCarrier (L : EuclideanLollipop) :
    L.carrier = {p : R2 | toEuclideanR2 p ∈ euclideanCarrier L} := by
  ext p
  unfold EuclideanLollipop.carrier euclideanCarrier
  constructor
  · intro hp
    rcases hp with hcircle | hray
    · exact Or.inl
        ((mem_circleSet_iff_mem_euclideanSphere L.radius_pos.le).1 hcircle)
    · exact Or.inr
        ((mem_raySet_iff_mem_euclideanRaySet
          (p := p) (anchor := L.anchor) (direction := L.rayDirection)).1 hray)
  · intro hp
    rcases hp with hcircle | hray
    · exact Or.inl
        ((mem_circleSet_iff_mem_euclideanSphere L.radius_pos.le).2 hcircle)
    · exact Or.inr
        ((mem_raySet_iff_mem_euclideanRaySet
          (p := p) (anchor := L.anchor) (direction := L.rayDirection)).2 hray)

/-- Primitive carrier intersection is the preimage of the lifted carrier
intersection. -/
theorem pairIntersectionSet_eq_preimage_euclideanPairIntersectionSet
    (L M : EuclideanLollipop) :
    pairIntersectionSet L M =
      {p : R2 | toEuclideanR2 p ∈ euclideanPairIntersectionSet L M} := by
  ext p
  simp [pairIntersectionSet, euclideanPairIntersectionSet,
    carrier_eq_preimage_euclideanCarrier]

/-- A lifted carrier intersection splits into the four circle/ray component
types. -/
theorem mem_euclideanPairIntersectionSet_iff
    {L M : EuclideanLollipop} {p : EuclideanR2} :
    p ∈ euclideanPairIntersectionSet L M ↔
      p ∈ euclideanCircleCircleSet L M ∨
        p ∈ euclideanCircleRaySet L M ∨
          p ∈ euclideanRayCircleSet L M ∨
            p ∈ euclideanRayRaySet L M := by
  unfold euclideanPairIntersectionSet euclideanCarrier
    euclideanCircleCircleSet euclideanCircleRaySet
    euclideanRayCircleSet euclideanRayRaySet
  constructor
  · rintro ⟨hL, hM⟩
    rcases hL with hLcircle | hLray
    · rcases hM with hMcircle | hMray
      · exact Or.inl ⟨hLcircle, hMcircle⟩
      · exact Or.inr (Or.inl ⟨hLcircle, hMray⟩)
    · rcases hM with hMcircle | hMray
      · exact Or.inr (Or.inr (Or.inl ⟨hLray, hMcircle⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hLray, hMray⟩))
  · intro h
    rcases h with hcc | hcr | hrc | hrr
    · exact ⟨Or.inl hcc.1, Or.inl hcc.2⟩
    · exact ⟨Or.inl hcr.1, Or.inr hcr.2⟩
    · exact ⟨Or.inr hrc.1, Or.inl hrc.2⟩
    · exact ⟨Or.inr hrr.1, Or.inr hrr.2⟩

/-- Specialization of mathlib's two-sphere theorem: if two lifted primitive
circles are distinct and already have two distinct common points, then every
other common point is one of those two. -/
theorem eq_or_eq_of_mem_euclideanCircleCircleSet_of_two_witnesses
    {L M : EuclideanLollipop}
    (hLM :
      euclideanSphere L.center L.radius ≠ euclideanSphere M.center M.radius)
    {p₁ p₂ p : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ euclideanCircleCircleSet L M)
    (hp₂ : p₂ ∈ euclideanCircleCircleSet L M)
    (hp : p ∈ euclideanCircleCircleSet L M) :
    p = p₁ ∨ p = p₂ := by
  have hd : Module.finrank ℝ EuclideanR2 = 2 := by
    simp [EuclideanR2]
  exact
    EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := EuclideanR2) (P := EuclideanR2)
      (s₁ := euclideanSphere L.center L.radius)
      (s₂ := euclideanSphere M.center M.radius)
      hd hLM hp₁₂ hp₁.1 hp₂.1 hp.1 hp₁.2 hp₂.2 hp.2

/-- A lifted ray point lies on the affine line through the anchor in the ray
direction. -/
theorem mem_anchor_line_of_mem_euclideanRaySet
    (L : EuclideanLollipop) {p : EuclideanR2}
    (hp : p ∈ euclideanRaySet L.anchor L.rayDirection) :
    p ∈ AffineSubspace.mk' (toEuclideanR2 L.anchor)
      (ℝ ∙ toEuclideanR2 L.rayDirection) := by
  rcases hp with ⟨t, _ht, rfl⟩
  rw [AffineSubspace.mem_mk']
  simpa using
    Submodule.smul_mem (ℝ ∙ toEuclideanR2 L.rayDirection) t
      (Submodule.mem_span_singleton_self (toEuclideanR2 L.rayDirection))

/-- A lifted ray point lies on the named supporting affine line of the ray. -/
theorem mem_euclideanRayLine_of_mem_euclideanRaySet
    (L : EuclideanLollipop) {p : EuclideanR2}
    (hp : p ∈ euclideanRaySet L.anchor L.rayDirection) :
    p ∈ euclideanRayLine L := by
  rw [euclideanRayLine_eq_mk']
  exact mem_anchor_line_of_mem_euclideanRaySet L hp

/-- A point in a ray-circle component lies on the named supporting line of
the ray. -/
theorem mem_euclideanRayLine_of_mem_euclideanRayCircleSet
    {L M : EuclideanLollipop} {p : EuclideanR2}
    (hp : p ∈ euclideanRayCircleSet L M) :
    p ∈ euclideanRayLine L :=
  mem_euclideanRayLine_of_mem_euclideanRaySet L hp.1

/-- A point in a circle-ray component lies on the named supporting line of
the ray. -/
theorem mem_euclideanRayLine_of_mem_euclideanCircleRaySet
    {L M : EuclideanLollipop} {p : EuclideanR2}
    (hp : p ∈ euclideanCircleRaySet L M) :
    p ∈ euclideanRayLine M :=
  mem_euclideanRayLine_of_mem_euclideanRaySet M hp.2

/-- If the center of a circle is farther from a ray's supporting line than the
circle radius, then the circle-ray component is empty.  This is a convenient
mathlib projection/`infDist` certificate for one common close/intriguing
savings branch. -/
theorem euclideanCircleRaySet_empty_of_radius_lt_infDist_rayLine
    {L M : EuclideanLollipop}
    (hsep :
      L.radius <
        Metric.infDist (toEuclideanR2 L.center)
          (euclideanRayLine M : Set EuclideanR2)) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleRaySet L M := by
  intro p hp
  have hp_line : p ∈ (euclideanRayLine M : Set EuclideanR2) :=
    mem_euclideanRayLine_of_mem_euclideanCircleRaySet hp
  have hp_sphere :
      dist p (toEuclideanR2 L.center) = L.radius :=
    EuclideanGeometry.mem_sphere.1 hp.1
  have hle :
      Metric.infDist (toEuclideanR2 L.center)
          (euclideanRayLine M : Set EuclideanR2) ≤
        dist (toEuclideanR2 L.center) p :=
    Metric.infDist_le_dist_of_mem hp_line
  rw [dist_comm (toEuclideanR2 L.center) p, hp_sphere] at hle
  linarith

/-- Symmetric line-distance certificate for an empty ray-circle component. -/
theorem euclideanRayCircleSet_empty_of_radius_lt_infDist_rayLine
    {L M : EuclideanLollipop}
    (hsep :
      M.radius <
        Metric.infDist (toEuclideanR2 M.center)
          (euclideanRayLine L : Set EuclideanR2)) :
    ∀ p : EuclideanR2, p ∉ euclideanRayCircleSet L M := by
  intro p hp
  have hp_line : p ∈ (euclideanRayLine L : Set EuclideanR2) :=
    mem_euclideanRayLine_of_mem_euclideanRayCircleSet hp
  have hp_sphere :
      dist p (toEuclideanR2 M.center) = M.radius :=
    EuclideanGeometry.mem_sphere.1 hp.2
  have hle :
      Metric.infDist (toEuclideanR2 M.center)
          (euclideanRayLine L : Set EuclideanR2) ≤
        dist (toEuclideanR2 M.center) p :=
    Metric.infDist_le_dist_of_mem hp_line
  rw [dist_comm (toEuclideanR2 M.center) p, hp_sphere] at hle
  linarith

/-- A concrete certificate that the circle of `L` does not meet the ray of
`M`, witnessed by separation from the ray's supporting line. -/
structure CircleRayNoMeetData (L M : EuclideanLollipop) : Type where
  radius_lt_infDist_rayLine :
    L.radius <
      Metric.infDist (toEuclideanR2 L.center)
        (euclideanRayLine M : Set EuclideanR2)

namespace CircleRayNoMeetData

/-- A circle-ray no-meet certificate proves that the lifted circle-ray
component is empty. -/
theorem empty {L M : EuclideanLollipop}
    (D : CircleRayNoMeetData L M) :
    ∀ p : EuclideanR2, p ∉ euclideanCircleRaySet L M :=
  euclideanCircleRaySet_empty_of_radius_lt_infDist_rayLine
    D.radius_lt_infDist_rayLine

end CircleRayNoMeetData

/-- A concrete certificate that the ray of `L` does not meet the circle of
`M`, witnessed by separation from the ray's supporting line. -/
structure RayCircleNoMeetData (L M : EuclideanLollipop) : Type where
  radius_lt_infDist_rayLine :
    M.radius <
      Metric.infDist (toEuclideanR2 M.center)
        (euclideanRayLine L : Set EuclideanR2)

namespace RayCircleNoMeetData

/-- A ray-circle no-meet certificate proves that the lifted ray-circle
component is empty. -/
theorem empty {L M : EuclideanLollipop}
    (D : RayCircleNoMeetData L M) :
    ∀ p : EuclideanR2, p ∉ euclideanRayCircleSet L M :=
  euclideanRayCircleSet_empty_of_radius_lt_infDist_rayLine
    D.radius_lt_infDist_rayLine

end RayCircleNoMeetData

/-- A point in a ray-ray component lies on the named supporting line of the
first ray. -/
theorem mem_left_euclideanRayLine_of_mem_euclideanRayRaySet
    {L M : EuclideanLollipop} {p : EuclideanR2}
    (hp : p ∈ euclideanRayRaySet L M) :
    p ∈ euclideanRayLine L :=
  mem_euclideanRayLine_of_mem_euclideanRaySet L hp.1

/-- A point in a ray-ray component lies on the named supporting line of the
second ray. -/
theorem mem_right_euclideanRayLine_of_mem_euclideanRayRaySet
    {L M : EuclideanLollipop} {p : EuclideanR2}
    (hp : p ∈ euclideanRayRaySet L M) :
    p ∈ euclideanRayLine M :=
  mem_euclideanRayLine_of_mem_euclideanRaySet M hp.2

/-- If the two supporting ray lines are disjoint as sets, then the actual
ray-ray component is empty. -/
theorem euclideanRayRaySet_empty_of_rayLine_disjoint
    {L M : EuclideanLollipop}
    (hdisj :
      Disjoint (euclideanRayLine L : Set EuclideanR2)
        (euclideanRayLine M : Set EuclideanR2)) :
    ∀ p : EuclideanR2, p ∉ euclideanRayRaySet L M := by
  intro p hp
  have hpL : p ∈ (euclideanRayLine L : Set EuclideanR2) :=
    mem_left_euclideanRayLine_of_mem_euclideanRayRaySet hp
  have hpM : p ∈ (euclideanRayLine M : Set EuclideanR2) :=
    mem_right_euclideanRayLine_of_mem_euclideanRayRaySet hp
  exact (Set.disjoint_left.1 hdisj hpL) hpM

/-- A concrete certificate that the two ray components do not meet, witnessed
by disjoint supporting lines. -/
structure RayRayNoMeetData (L M : EuclideanLollipop) : Type where
  rayLine_disjoint :
    Disjoint (euclideanRayLine L : Set EuclideanR2)
      (euclideanRayLine M : Set EuclideanR2)

namespace RayRayNoMeetData

/-- A ray-ray no-meet certificate proves that the lifted ray-ray component is
empty. -/
theorem empty {L M : EuclideanLollipop}
    (D : RayRayNoMeetData L M) :
    ∀ p : EuclideanR2, p ∉ euclideanRayRaySet L M :=
  euclideanRayRaySet_empty_of_rayLine_disjoint D.rayLine_disjoint

end RayRayNoMeetData

/-- Two distinct common points of two ray supporting lines force the two
supporting lines to be equal. -/
theorem euclideanRayLine_eq_of_two_common_points
    {L M : EuclideanLollipop} {p₁ p₂ : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁L : p₁ ∈ euclideanRayLine L)
    (hp₂L : p₂ ∈ euclideanRayLine L)
    (hp₁M : p₁ ∈ euclideanRayLine M)
    (hp₂M : p₂ ∈ euclideanRayLine M) :
    euclideanRayLine L = euclideanRayLine M := by
  have hL : line[ℝ, p₁, p₂] = euclideanRayLine L :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁L hp₂L hp₁₂
  have hM : line[ℝ, p₁, p₂] = euclideanRayLine M :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁M hp₂M hp₁₂
  exact hL.symm.trans hM

/-- Two distinct points in a ray-ray component force equality of the two
supporting ray lines. -/
theorem euclideanRayLine_eq_of_two_mem_euclideanRayRaySet
    {L M : EuclideanLollipop} {p₁ p₂ : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ euclideanRayRaySet L M)
    (hp₂ : p₂ ∈ euclideanRayRaySet L M) :
    euclideanRayLine L = euclideanRayLine M := by
  exact euclideanRayLine_eq_of_two_common_points hp₁₂
    (mem_left_euclideanRayLine_of_mem_euclideanRayRaySet hp₁)
    (mem_left_euclideanRayLine_of_mem_euclideanRayRaySet hp₂)
    (mem_right_euclideanRayLine_of_mem_euclideanRayRaySet hp₁)
    (mem_right_euclideanRayLine_of_mem_euclideanRayRaySet hp₂)

/-- If two ray supporting lines are different, their lifted ray-ray component
contains at most one point. -/
theorem eq_of_mem_euclideanRayRaySet_of_rayLine_ne
    {L M : EuclideanLollipop}
    (hline : euclideanRayLine L ≠ euclideanRayLine M)
    {p₁ p₂ : EuclideanR2}
    (hp₁ : p₁ ∈ euclideanRayRaySet L M)
    (hp₂ : p₂ ∈ euclideanRayRaySet L M) :
    p₁ = p₂ := by
  by_contra hp₁₂
  exact hline
    (euclideanRayLine_eq_of_two_mem_euclideanRayRaySet hp₁₂ hp₁ hp₂)

/-- A ray supporting line and a Euclidean sphere have at most two common
points once two distinct common points have been named. -/
theorem eq_or_eq_of_mem_euclideanSphere_of_mem_euclideanRayLine_of_two_witnesses
    {s : EuclideanGeometry.Sphere EuclideanR2}
    {L : EuclideanLollipop}
    {p₁ p₂ p : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁_sphere : p₁ ∈ s)
    (hp₂_sphere : p₂ ∈ s)
    (hp_sphere : p ∈ s)
    (hp₁_line : p₁ ∈ euclideanRayLine L)
    (hp₂_line : p₂ ∈ euclideanRayLine L)
    (hp_line : p ∈ euclideanRayLine L) :
    p = p₁ ∨ p = p₂ := by
  have hline : line[ℝ, p₁, p₂] = euclideanRayLine L :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁_line hp₂_line hp₁₂
  have hp_line_pair : p ∈ line[ℝ, p₁, p₂] := by
    rwa [hline]
  have hp₂_cases :
      p₂ = p₁ ∨ p₂ = s.secondInter p₁ (p₂ -ᵥ p₁) := by
    exact
      ((s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
        hp₁_sphere (right_mem_affineSpan_pair ℝ p₁ p₂)).2 hp₂_sphere)
  have hsecond : s.secondInter p₁ (p₂ -ᵥ p₁) = p₂ := by
    rcases hp₂_cases with hp₂_eq | hp₂_eq
    · exact False.elim (hp₁₂ hp₂_eq.symm)
    · exact hp₂_eq.symm
  have hp_cases : p = p₁ ∨ p = s.secondInter p₁ (p₂ -ᵥ p₁) := by
    exact
      ((s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
        hp₁_sphere hp_line_pair).2 hp_sphere)
  rcases hp_cases with hp_eq | hp_eq
  · exact Or.inl hp_eq
  · exact Or.inr (hp_eq.trans hsecond)

/-- A circle-ray component has at most two points once two distinct component
points have been named. -/
theorem eq_or_eq_of_mem_euclideanCircleRaySet_of_two_witnesses
    {L M : EuclideanLollipop} {p₁ p₂ p : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ euclideanCircleRaySet L M)
    (hp₂ : p₂ ∈ euclideanCircleRaySet L M)
    (hp : p ∈ euclideanCircleRaySet L M) :
    p = p₁ ∨ p = p₂ := by
  exact eq_or_eq_of_mem_euclideanSphere_of_mem_euclideanRayLine_of_two_witnesses
    (s := euclideanSphere L.center L.radius)
    (L := M) hp₁₂
    hp₁.1 hp₂.1 hp.1
    (mem_euclideanRayLine_of_mem_euclideanCircleRaySet hp₁)
    (mem_euclideanRayLine_of_mem_euclideanCircleRaySet hp₂)
    (mem_euclideanRayLine_of_mem_euclideanCircleRaySet hp)

/-- A ray-circle component has at most two points once two distinct component
points have been named. -/
theorem eq_or_eq_of_mem_euclideanRayCircleSet_of_two_witnesses
    {L M : EuclideanLollipop} {p₁ p₂ p : EuclideanR2}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ euclideanRayCircleSet L M)
    (hp₂ : p₂ ∈ euclideanRayCircleSet L M)
    (hp : p ∈ euclideanRayCircleSet L M) :
    p = p₁ ∨ p = p₂ := by
  exact eq_or_eq_of_mem_euclideanSphere_of_mem_euclideanRayLine_of_two_witnesses
    (s := euclideanSphere M.center M.radius)
    (L := L) hp₁₂
    hp₁.2 hp₂.2 hp.2
    (mem_euclideanRayLine_of_mem_euclideanRayCircleSet hp₁)
    (mem_euclideanRayLine_of_mem_euclideanRayCircleSet hp₂)
    (mem_euclideanRayLine_of_mem_euclideanRayCircleSet hp)

end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
# Coordinates and normalized bearings for concrete lollipops

The old combinatorial backend expects centers in `Fin 2 → ℝ`, radii, and one
normalized angle in `[0,1)`.  This file derives all of them from the concrete
`center/radial` model.  In particular, the angle is not an independent field.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd

open Set

abbrev R2 := TheoremOneEndToEnd.PaulsenLinearAlgebra.R2

namespace R2

def ofPoint (p : Point) : R2 := fun i => p i

def toPoint (p : R2) : Point :=
  TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2 p

@[simp] theorem ofPoint_apply (p : Point) (i : Fin 2) : ofPoint p i = p i := rfl
@[simp] theorem toPoint_apply (p : R2) (i : Fin 2) : toPoint p i = p i :=
  TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_apply p i

@[simp] theorem ofPoint_toPoint (p : R2) : ofPoint (toPoint p) = p := by
  ext i
  exact toPoint_apply p i

@[simp] theorem toPoint_ofPoint (p : Point) : toPoint (ofPoint p) = p := by
  ext i
  exact toPoint_apply (ofPoint p) i

@[simp] theorem ofPoint_add (x y : Point) :
    ofPoint (x + y) = ofPoint x + ofPoint y := by ext i; rfl

@[simp] theorem ofPoint_sub (x y : Point) :
    ofPoint (x - y) = ofPoint x - ofPoint y := by ext i; rfl

@[simp] theorem ofPoint_smul (a : ℝ) (x : Point) :
    ofPoint (a • x) = a • ofPoint x := by ext i; rfl

@[simp] theorem toPoint_add (x y : R2) :
    toPoint (x + y) = toPoint x + toPoint y :=
  TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_add x y

@[simp] theorem toPoint_sub (x y : R2) :
    toPoint (x - y) = toPoint x - toPoint y :=
  TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_sub x y

@[simp] theorem toPoint_smul (a : ℝ) (x : R2) :
    toPoint (a • x) = a • toPoint x :=
  TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_smul a x

/-- Squared norm in the two coordinate models. -/
theorem norm_sq_toPoint (x : R2) :
    ‖toPoint x‖ ^ 2 =
      TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2 x := by
  calc
    ‖toPoint x‖ ^ 2 = dist (toPoint x) (toPoint 0) ^ 2 := by
      rw [show toPoint 0 = (0 : Point) by ext i; simp [toPoint]]
      rw [dist_zero_right]
    _ = TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2 x 0 := by
      simpa [toPoint] using
        (TheoremOneManuscript.PrimitiveGeometry.distSq2_eq_euclidean_dist_sq x 0).symm
    _ = TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2 x := by
      simp [TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2]

end R2

/-- Polar-coordinate existence in normalized-turn form.

This is the only trigonometric API port in the coordinate layer.  The proof uses
the complex argument, adds one full turn when negative, and divides by `2π`. -/
theorem exists_normalized_angle
    (u : R2)
    (hu : TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2 u = 1) :
    ∃ θ : ℝ,
      0 ≤ θ ∧ θ < 1 ∧
      u = TheoremOneManuscript.PrimitiveGeometry.angleDirection
        (2 * Real.pi * θ) := by
  have hxy : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
      TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2 at hu
    nlinarith
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    nlinarith
  let z : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  have hnormSq : Complex.normSq z = 1 := by
    simpa [z, Complex.normSq_add_mul_I] using hxy
  have hnormSq' : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq]
  have hnorm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z, hnormSq']
  have hz : z ≠ 0 := by
    intro hz0
    have : ‖z‖ = 0 := by simp [hz0]
    linarith
  let φ : ℝ := Complex.arg z
  have hcos : Real.cos φ = u 0 := by
    have := Complex.norm_mul_cos_arg z
    simpa [φ, z, hnorm] using this
  have hsin : Real.sin φ = u 1 := by
    have := Complex.norm_mul_sin_arg z
    simpa [φ, z, hnorm] using this
  have hlo : -Real.pi < φ := by
    simpa [φ] using Complex.neg_pi_lt_arg z
  have hhi : φ ≤ Real.pi := by
    simpa [φ] using Complex.arg_le_pi z
  by_cases hφ : φ < 0
  · refine ⟨(φ + 2 * Real.pi) / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact div_nonneg (by nlinarith [Real.pi_pos, hlo]) Real.two_pi_pos.le
    · apply (div_lt_one (by positivity : 0 < 2 * Real.pi)).2
      nlinarith [Real.pi_pos]
    · ext i
      have hangle :
          2 * Real.pi * ((φ + 2 * Real.pi) / (2 * Real.pi)) =
            φ + 2 * Real.pi := by
        field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]
      fin_cases i
      · simp [hangle, TheoremOneManuscript.PrimitiveGeometry.angleDirection,
          TheoremOneManuscript.PrimitiveGeometry.point2,
          Real.cos_add_two_pi, hcos]
      · simp [hangle, TheoremOneManuscript.PrimitiveGeometry.angleDirection,
          TheoremOneManuscript.PrimitiveGeometry.point2,
          Real.sin_add_two_pi, hsin]
  · have hφ0 : 0 ≤ φ := le_of_not_gt hφ
    refine ⟨φ / (2 * Real.pi), div_nonneg hφ0 (by positivity), ?_, ?_⟩
    · apply (div_lt_one (by positivity : 0 < 2 * Real.pi)).2
      nlinarith [Real.pi_pos]
    · ext i
      have hangle :
          2 * Real.pi * (φ / (2 * Real.pi)) = φ := by
        field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]
      fin_cases i
      · simpa [hangle, TheoremOneManuscript.PrimitiveGeometry.angleDirection,
          TheoremOneManuscript.PrimitiveGeometry.point2] using hcos.symm
      · simpa [hangle, TheoremOneManuscript.PrimitiveGeometry.angleDirection,
          TheoremOneManuscript.PrimitiveGeometry.point2] using hsin.symm

/-- A normalized angle chosen from the actual unit radial direction. -/
def normalizedDirection (L : Lollipop) : ℝ :=
  Classical.choose (exists_normalized_angle (R2.ofPoint L.unitRadial) (by
    rw [← R2.norm_sq_toPoint]
    simp))

@[simp] theorem normalizedDirection_nonneg (L : Lollipop) :
    0 ≤ normalizedDirection L :=
  (Classical.choose_spec
    (exists_normalized_angle (R2.ofPoint L.unitRadial) (by
      rw [← R2.norm_sq_toPoint]; simp))).1

@[simp] theorem normalizedDirection_lt_one (L : Lollipop) :
    normalizedDirection L < 1 :=
  (Classical.choose_spec
    (exists_normalized_angle (R2.ofPoint L.unitRadial) (by
      rw [← R2.norm_sq_toPoint]; simp))).2.1

@[simp] theorem unitRadial_bearing (L : Lollipop) :
    R2.ofPoint L.unitRadial =
      TheoremOneManuscript.PrimitiveGeometry.angleDirection
        (2 * Real.pi * normalizedDirection L) :=
  (Classical.choose_spec
    (exists_normalized_angle (R2.ofPoint L.unitRadial) (by
      rw [← R2.norm_sq_toPoint]; simp))).2.2

/-- Concrete lollipop viewed by the existing primitive-coordinate library. -/
def toPrimitive (L : Lollipop) :
    TheoremOneManuscript.PrimitiveGeometry.EuclideanLollipop where
  center := R2.ofPoint L.center
  radius := L.radius
  radius_pos := L.radius_pos
  anchor := R2.ofPoint L.anchor
  rayDirection := R2.ofPoint L.unitRadial
  rayDirection_ne_zero := by
    intro h
    have hpoint : L.unitRadial = 0 := by
      have hzero : R2.toPoint (0 : R2) = (0 : Point) := by
        ext i
        simp [R2.toPoint]
      exact (R2.toPoint_ofPoint L.unitRadial).symm.trans
        ((congrArg R2.toPoint h).trans hzero)
    have hnorm0 : ‖L.unitRadial‖ = 0 := by simp [hpoint]
    linarith [L.norm_unitRadial]
  anchor_on_circle := by
    unfold TheoremOneManuscript.PrimitiveGeometry.circleSet
    change TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
        (R2.ofPoint L.anchor) (R2.ofPoint L.center) = L.radius ^ 2
    rw [TheoremOneManuscript.PrimitiveGeometry.distSq2_eq_euclidean_dist_sq]
    rw [show TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
          (R2.ofPoint L.anchor) = L.anchor by
        simpa [R2.toPoint] using R2.toPoint_ofPoint L.anchor]
    rw [show TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
          (R2.ofPoint L.center) = L.center by
        simpa [R2.toPoint] using R2.toPoint_ofPoint L.center]
    simp [Lollipop.anchor, Lollipop.radius, dist_eq_norm]
  normalizedDirection := normalizedDirection L
  normalizedDirection_nonneg := normalizedDirection_nonneg L
  normalizedDirection_lt_one := normalizedDirection_lt_one L

@[simp] theorem toPrimitive_hasNormalizedBearing (L : Lollipop) :
    (toPrimitive L).HasNormalizedBearing := by
  exact unitRadial_bearing L

/-- Coordinate maps consumed by the existing upper backend. -/
def centerR2 {n : ℕ} (A : Arrangement n) : Fin n → R2 :=
  fun i => R2.ofPoint (A i).center

def radiusR {n : ℕ} (A : Arrangement n) : Fin n → ℝ :=
  fun i => (A i).radius

def direction01 {n : ℕ} (A : Arrangement n) : Fin n → ℝ :=
  fun i => normalizedDirection (A i)

@[simp] theorem radiusR_pos {n : ℕ} (A : Arrangement n) :
    ∀ i, 0 < radiusR A i := fun i => (A i).radius_pos

@[simp] theorem direction01_nonneg {n : ℕ} (A : Arrangement n) :
    ∀ i, 0 ≤ direction01 A i := fun i => normalizedDirection_nonneg (A i)

@[simp] theorem direction01_lt_one {n : ℕ} (A : Arrangement n) :
    ∀ i, direction01 A i < 1 := fun i => normalizedDirection_lt_one (A i)

/-- Close normalized bearings imply a nonnegative dot product of actual stem
directions. -/
theorem radial_dot_nonneg_of_cyclicClose
    {L M : Lollipop}
    (hclose : TheoremOneEndToEnd.CloseDirection.cyclicClosePair
      (normalizedDirection L) (normalizedDirection M)) :
    0 ≤ TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2
      (R2.ofPoint L.unitRadial) (R2.ofPoint M.unitRadial) := by
  exact TheoremOneManuscript.PrimitiveGeometry.EuclideanLollipop.dot2_rayDirection_nonneg_of_cyclicClosePair
      (toPrimitive_hasNormalizedBearing L)
      (toPrimitive_hasNormalizedBearing M) hclose

/-- Paulsen's squared-distance coordinates agree with the concrete Euclidean
metric on points. -/
theorem distSq2_ofPoint_eq_dist_sq (x y : Point) :
    TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
      (R2.ofPoint x) (R2.ofPoint y) = dist x y ^ 2 := by
  have hx :
      TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
        (R2.ofPoint x) = x := by
    ext i
    exact TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_apply
      (R2.ofPoint x) i
  have hy :
      TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
        (R2.ofPoint y) = y := by
    ext i
    exact TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2_apply
      (R2.ofPoint y) i
  simpa [hx, hy] using
    TheoremOneManuscript.PrimitiveGeometry.distSq2_eq_euclidean_dist_sq
      (R2.ofPoint x) (R2.ofPoint y)

end EndToEnd
end Concrete
end Lollipop

/-!
# One-point compactification and the robust pair excess

For arbitrary, possibly degenerate arrangements, a finite crossing-point count
is not the correct pair invariant.  We use

`q(L,M) = #π₀(Ĺ ∩ M̂) - 1`,

where every compactified carrier contains the common point at infinity.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd

open Set

abbrev Sphere2 := OnePoint Point

def finitePoint (x : Point) : Sphere2 := OnePoint.some x

def infinity : Sphere2 := OnePoint.infty

@[simp] theorem finitePoint_injective : Function.Injective finitePoint := by
  intro x y h
  simpa [finitePoint] using h

@[simp] theorem finitePoint_ne_infinity (x : Point) :
    finitePoint x ≠ infinity := by simp [finitePoint, infinity]

def finiteLift (S : Set Point) : Set Sphere2 := finitePoint '' S

@[simp] theorem mem_finiteLift_iff {S : Set Point} {x : Point} :
    finitePoint x ∈ finiteLift S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact finitePoint_injective hxy ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

@[simp] theorem infinity_not_mem_finiteLift (S : Set Point) :
    infinity ∉ finiteLift S := by
  rintro ⟨x, _, hx⟩
  exact finitePoint_ne_infinity x hx

/-- Compactified carrier. -/
def hatCarrier (L : Lollipop) : Set Sphere2 :=
  finiteLift L.carrier ∪ {infinity}

@[simp] theorem infinity_mem_hatCarrier (L : Lollipop) :
    infinity ∈ hatCarrier L := by simp [hatCarrier]

@[simp] theorem finitePoint_mem_hatCarrier_iff (L : Lollipop) (x : Point) :
    finitePoint x ∈ hatCarrier L ↔ x ∈ L.carrier := by
  simp [hatCarrier]

/-- Compactified arrangement union.  The explicit infinity term also makes the
empty arrangement correct. -/
def hatOccupied {n : ℕ} (A : Arrangement n) : Set Sphere2 :=
  (⋃ i, hatCarrier (A i)) ∪ {infinity}

@[simp] theorem infinity_mem_hatOccupied {n : ℕ} (A : Arrangement n) :
    infinity ∈ hatOccupied A := by simp [hatOccupied]

@[simp] theorem finitePoint_mem_hatOccupied_iff {n : ℕ}
    (A : Arrangement n) (x : Point) :
    finitePoint x ∈ hatOccupied A ↔ x ∈ occupied A := by
  simp [hatOccupied, occupied]

/-- Number of connected components of a subspace. -/
def componentCount {X : Type*} [TopologicalSpace X] (S : Set X) : ℕ :=
  Nat.card (ConnectedComponents S)

/-- Region count is component count of the ordinary occupied complement. -/
theorem regionCount_eq_componentCount_compl {n : ℕ} (A : Arrangement n) :
    regionCount A = componentCount ((occupied A)ᶜ) := by
  rfl

def hatPairIntersection (L M : Lollipop) : Set Sphere2 :=
  hatCarrier L ∩ hatCarrier M

@[simp] theorem infinity_mem_hatPairIntersection (L M : Lollipop) :
    infinity ∈ hatPairIntersection L M :=
  ⟨infinity_mem_hatCarrier L, infinity_mem_hatCarrier M⟩

/-- Robust pair excess, valid for tangent, coincident, and overlapping pairs. -/
def pairExcessNat (L M : Lollipop) : ℕ :=
  componentCount (hatPairIntersection L M) - 1

def pairExcess (L M : Lollipop) : ℚ := pairExcessNat L M

@[simp] theorem hatPairIntersection_symm (L M : Lollipop) :
    hatPairIntersection L M = hatPairIntersection M L := by
  simp [hatPairIntersection, inter_comm]

@[simp] theorem pairExcessNat_symm (L M : Lollipop) :
    pairExcessNat L M = pairExcessNat M L := by
  simp [pairExcessNat, hatPairIntersection_symm]

@[simp] theorem pairExcess_symm (L M : Lollipop) :
    pairExcess L M = pairExcess M L := by
  simp [pairExcess, pairExcessNat_symm]

def pairExcessTable {n : ℕ} (A : Arrangement n) : Fin n → Fin n → ℚ :=
  fun i j => pairExcess (A i) (A j)

@[simp] theorem pairExcessTable_symm {n : ℕ} (A : Arrangement n)
    (i j : Fin n) : pairExcessTable A i j = pairExcessTable A j i :=
  pairExcess_symm (A i) (A j)

end EndToEnd
end Concrete
end Lollipop

/-!
# Connected-component fibre bookkeeping

This module contains generic quotient-level cardinality lemmas for inclusions
of subspaces.  It is intended for the eventual planar insertion proof: if a
new carrier splits at most one old complementary component into two pieces,
then the total number of connected components rises by at most one, and exact
two-sided splitting gives equality.

No planar geometry is assumed here.  All maps are induced by actual continuous
subtype inclusions and Mathlib's `ConnectedComponents` quotient.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace ComponentFibers

open Set Function BigOperators

universe u v

/-- The fibre of a function over a point, packaged as a subtype. -/
abbrev Fiber {A : Type u} {B : Type v} (f : A → B) (b : B) :=
  {a : A // f a = b}

/-- Every type is equivalent to the sigma type of the fibres of a function. -/
noncomputable def fiberSigmaEquiv {A : Type u} {B : Type v} (f : A → B) :
    A ≃ Σ b : B, Fiber f b where
  toFun a := ⟨f a, ⟨a, rfl⟩⟩
  invFun x := x.2.1
  left_inv := by intro a; rfl
  right_inv := by rintro ⟨b, a, ha⟩; subst b; rfl

section ComponentMaps

variable {X : Type u} [TopologicalSpace X]

/-- Inclusion of one set into another, as a continuous subtype map. -/
def inclusion {S T : Set X} (hST : S ⊆ T) : S → T :=
  fun x => ⟨x.1, hST x.2⟩

theorem continuous_inclusion {S T : Set X} (hST : S ⊆ T) :
    Continuous (inclusion hST) :=
  Continuous.subtype_mk continuous_subtype_val (fun x => hST x.2)

/-- Component map induced by a set inclusion. -/
def inclusionMap {S T : Set X} (hST : S ⊆ T) :
    ConnectedComponents S → ConnectedComponents T :=
  (continuous_inclusion hST).connectedComponentsMap

@[simp] theorem inclusionMap_mk {S T : Set X}
    (hST : S ⊆ T) (x : S) :
    inclusionMap hST (ConnectedComponents.mk x) =
      ConnectedComponents.mk (inclusion hST x) := by
  simp [inclusionMap]

end ComponentMaps

section FibreCardinality

variable {A : Type u} {B : Type v}
variable (f : A → B)

/-- A subsingleton fibre is finite. -/
theorem finite_fiber_of_subsingleton
    (b : B) [Subsingleton (Fiber f b)] :
    Finite (Fiber f b) :=
  Finite.of_injective (fun _ : Fiber f b => PUnit.unit)
    (fun a c _ => Subsingleton.elim a c)

/-- Fibrewise finiteness implies finiteness of the source. -/
theorem finite_source_of_finite_fibers
    [Finite B]
    (hfinite : ∀ b : B, Finite (Fiber f b)) :
    Finite A := by
  letI : ∀ b : B, Finite (Fiber f b) := hfinite
  exact Finite.of_injective (fiberSigmaEquiv f).toFun
    (fiberSigmaEquiv f).injective

/-- Cardinality of a source as a sum of cardinalities of its fibres. -/
theorem natCard_eq_sum_fibers
    [Fintype B]
    (hfinite : ∀ b : B, Finite (Fiber f b)) :
    Nat.card A = ∑ b : B, Nat.card (Fiber f b) := by
  letI : ∀ b : B, Finite (Fiber f b) := hfinite
  rw [Nat.card_congr (fiberSigmaEquiv f), Nat.card_sigma]

end FibreCardinality

private theorem sum_if_eq_two_else_one
    {β : Type*} [Fintype β] [DecidableEq β] (a : β) :
    (∑ b : β, if b = a then (2 : ℕ) else 1) = Fintype.card β + 1 := by
  rw [Finset.sum_eq_add_sum_diff_singleton
    (s := Finset.univ) (i := a)
    (f := fun b => if b = a then (2 : ℕ) else 1) (by simp)]
  have hsum :
      (∑ x ∈ Finset.univ \ {a}, if x = a then (2 : ℕ) else 1) =
        ∑ x ∈ Finset.univ \ {a}, (1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp at hx
    simp [hx]
  rw [hsum]
  have hsumConst :
      (∑ x ∈ Finset.univ \ {a}, (1 : ℕ)) =
        (Finset.univ \ {a}).card := by
    simp
  rw [hsumConst]
  have hcard :
      (Finset.univ \ {a}).card = Fintype.card β - 1 := by
    rw [Finset.card_sdiff]
    simp
  have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [hcard]
  simp only [if_true]
  omega

section SplitBound

variable {X : Type u} [TopologicalSpace X]
variable {S T : Set X} (hST : S ⊆ T)

/-- Quotient-level data saying that only one target component may split, and
it has at most two source components above it. -/
structure OneComponentSplitData where
  active : ConnectedComponents T
  activeClassifier : Fiber (inclusionMap hST) active → Fin 2
  active_injective : Injective activeClassifier
  inactive_subsingleton :
    ∀ b : ConnectedComponents T, b ≠ active →
      Subsingleton (Fiber (inclusionMap hST) b)

/-- Exact splitting data: every target component survives and the active fibre
contains both values of its two-valued classifier. -/
structure ExactOneComponentSplitData extends OneComponentSplitData hST where
  componentMap_surjective : Surjective (inclusionMap hST)
  activeSide_surjective : Surjective activeClassifier

/-- The split data make every source fibre finite. -/
theorem finite_fiber_of_oneComponentSplit
    [Finite (ConnectedComponents T)]
    (d : OneComponentSplitData hST) :
    ∀ b : ConnectedComponents T,
      Finite (Fiber (inclusionMap hST) b) := by
  intro b
  by_cases hb : b = d.active
  · subst b
    exact Finite.of_injective d.activeClassifier d.active_injective
  · letI : Subsingleton (Fiber (inclusionMap hST) b) :=
      d.inactive_subsingleton b hb
    exact finite_fiber_of_subsingleton (inclusionMap hST) b

/-- In particular, finite target component count implies finite source
component count under one-component split data. -/
theorem finite_source_of_oneComponentSplit
    [Finite (ConnectedComponents T)]
    (d : OneComponentSplitData hST) :
    Finite (ConnectedComponents S) :=
  finite_source_of_finite_fibers (inclusionMap hST)
    (finite_fiber_of_oneComponentSplit hST d)

/-- The active fibre has cardinality at most two. -/
theorem active_fiber_natCard_le_two
    [Finite (ConnectedComponents T)]
    (d : OneComponentSplitData hST) :
    Nat.card (Fiber (inclusionMap hST) d.active) ≤ 2 := by
  simpa using
    (Nat.card_le_card_of_injective d.activeClassifier d.active_injective)

/-- Every inactive fibre has cardinality at most one. -/
theorem inactive_fiber_natCard_le_one
    [Finite (ConnectedComponents T)]
    (d : OneComponentSplitData hST)
    (b : ConnectedComponents T) (hb : b ≠ d.active) :
    Nat.card (Fiber (inclusionMap hST) b) ≤ 1 := by
  letI : Subsingleton (Fiber (inclusionMap hST) b) :=
    d.inactive_subsingleton b hb
  calc
    Nat.card (Fiber (inclusionMap hST) b) ≤ Nat.card Unit :=
      Nat.card_le_card_of_injective
        (fun _ : Fiber (inclusionMap hST) b => ())
        (fun a c _ => Subsingleton.elim a c)
    _ = 1 := by simp

/-- One target component with at most two descendants and all other target
components with at most one descendant give the sharp `+1` upper bound. -/
theorem componentCount_le_add_one_of_oneComponentSplit
    [Finite (ConnectedComponents T)]
    (d : OneComponentSplitData hST) :
    componentCount S ≤ componentCount T + 1 := by
  classical
  letI : Fintype (ConnectedComponents T) :=
    Fintype.ofFinite (ConnectedComponents T)
  let hfinite := finite_fiber_of_oneComponentSplit hST d
  letI : ∀ b : ConnectedComponents T,
      Finite (Fiber (inclusionMap hST) b) := hfinite
  letI : Finite (ConnectedComponents S) :=
    finite_source_of_oneComponentSplit hST d
  unfold componentCount
  rw [natCard_eq_sum_fibers (inclusionMap hST) hfinite]
  calc
    (∑ b : ConnectedComponents T,
        Nat.card (Fiber (inclusionMap hST) b)) ≤
        ∑ b : ConnectedComponents T,
          (if b = d.active then 2 else 1) := by
      exact Finset.sum_le_sum fun b _ => by
        by_cases hb : b = d.active
        · subst b
          simpa using active_fiber_natCard_le_two hST d
        · simpa [hb] using inactive_fiber_natCard_le_one hST d b hb
    _ = Nat.card (ConnectedComponents T) + 1 := by
      simpa [Nat.card_eq_fintype_card] using
        sum_if_eq_two_else_one d.active

/-- Exact data force the active fibre to have exactly two elements. -/
theorem active_fiber_natCard_eq_two
    [Finite (ConnectedComponents T)]
    (d : ExactOneComponentSplitData hST) :
    Nat.card (Fiber (inclusionMap hST) d.active) = 2 := by
  let e : Fiber (inclusionMap hST) d.active ≃ Fin 2 :=
    Equiv.ofBijective d.activeClassifier
      ⟨d.active_injective, d.activeSide_surjective⟩
  calc
    Nat.card (Fiber (inclusionMap hST) d.active) = Nat.card (Fin 2) :=
      Nat.card_congr e
    _ = 2 := by simp

/-- Surjectivity of the component map makes every inactive subsingleton fibre
have exactly one element. -/
theorem inactive_fiber_natCard_eq_one
    [Finite (ConnectedComponents T)]
    (d : ExactOneComponentSplitData hST)
    (b : ConnectedComponents T) (hb : b ≠ d.active) :
    Nat.card (Fiber (inclusionMap hST) b) = 1 := by
  letI : Subsingleton (Fiber (inclusionMap hST) b) :=
    d.inactive_subsingleton b hb
  have hnon : Nonempty (Fiber (inclusionMap hST) b) := by
    obtain ⟨a, ha⟩ := d.componentMap_surjective b
    exact ⟨⟨a, ha⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, hnon⟩

/-- Exact one-component splitting raises component count by exactly one. -/
theorem componentCount_eq_add_one_of_exactOneComponentSplit
    [Finite (ConnectedComponents T)]
    (d : ExactOneComponentSplitData hST) :
    componentCount S = componentCount T + 1 := by
  classical
  letI : Fintype (ConnectedComponents T) :=
    Fintype.ofFinite (ConnectedComponents T)
  let hfinite := finite_fiber_of_oneComponentSplit hST d.toOneComponentSplitData
  letI : ∀ b : ConnectedComponents T,
      Finite (Fiber (inclusionMap hST) b) := hfinite
  letI : Finite (ConnectedComponents S) :=
    finite_source_of_oneComponentSplit hST d.toOneComponentSplitData
  unfold componentCount
  rw [natCard_eq_sum_fibers (inclusionMap hST) hfinite]
  calc
    (∑ b : ConnectedComponents T,
        Nat.card (Fiber (inclusionMap hST) b)) =
        ∑ b : ConnectedComponents T,
          (if b = d.active then 2 else 1) := by
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hb : b = d.active
      · subst b
        simpa using active_fiber_natCard_eq_two hST d
      · simpa [hb] using inactive_fiber_natCard_eq_one hST d b hb
    _ = Nat.card (ConnectedComponents T) + 1 := by
      simpa [Nat.card_eq_fintype_card] using
        sum_if_eq_two_else_one d.active

end SplitBound

end ComponentFibers
end EndToEnd
end Concrete
end Lollipop

/-!
# Finite chains of one-component splits

This file iterates the quotient-level fibre-count theorem from
`ComponentFibers`.  A chain runs from the smaller free set to the larger free
set.  Each step is an inclusion whose component map has at most one
two-element fibre, so an `m`-step chain raises component count by at most `m`;
exact split data give equality.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace ComponentSplitChain

open Set

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A finite sequence of inclusions, each carrying a one-component split
certificate.  `snoc` appends the last inclusion. -/
inductive Chain : (m : ℕ) → Set X → Set X → Type u
  | nil (S : Set X) : Chain 0 S S
  | snoc {m : ℕ} {S T U : Set X}
      (head : Chain m S T)
      (hTU : T ⊆ U)
      (split : ComponentFibers.OneComponentSplitData hTU) :
      Chain (m + 1) S U

/-- A one-step chain. -/
noncomputable def Chain.singleton {S T : Set X}
    (hST : S ⊆ T) (split : ComponentFibers.OneComponentSplitData hST) :
    Chain 1 S T := by
  simpa using Chain.snoc (Chain.nil S) hST split

/-- Concatenation of split chains. -/
noncomputable def Chain.trans {m : ℕ} {S T : Set X}
    (left : Chain m S T) :
    ∀ {k : ℕ} {U : Set X}, Chain k T U → Chain (m + k) S U
  | 0, _, .nil _ => by simpa using left
  | _, _, .snoc head hVU split => by
      simpa [Nat.add_assoc] using
        Chain.snoc (Chain.trans left head) hVU split

/-- Explicit finiteness propagation along a chain. -/
@[reducible] noncomputable def Chain.finiteSourceExplicit :
    ∀ {m : ℕ} {S T : Set X}, Chain m S T →
      Finite (ConnectedComponents T) → Finite (ConnectedComponents S)
  | 0, _, _, .nil _, hfinite => hfinite
  | _, _, _, .snoc head hTU split, hfinite => by
      letI : Finite (ConnectedComponents _) := hfinite
      let hmiddle : Finite (ConnectedComponents _) :=
        ComponentFibers.finite_source_of_oneComponentSplit hTU split
      exact Chain.finiteSourceExplicit head hmiddle

/-- Typeclass form of finiteness propagation. -/
theorem Chain.finite_source {m : ℕ} {S T : Set X}
    (_chain : Chain m S T) [Finite (ConnectedComponents T)] :
    Finite (ConnectedComponents S) :=
  Chain.finiteSourceExplicit _chain inferInstance

/-- Explicit component-count bound along a chain. -/
theorem Chain.componentCount_le_explicit :
    ∀ {m : ℕ} {S T : Set X} (_chain : Chain m S T),
      Finite (ConnectedComponents T) →
      componentCount S ≤ componentCount T + m
  | 0, _, _, .nil _, _ => by simp
  | _, _, _, .snoc head hTU split, hfinite => by
      letI : Finite (ConnectedComponents _) := hfinite
      let hmiddle : Finite (ConnectedComponents _) :=
        ComponentFibers.finite_source_of_oneComponentSplit hTU split
      letI : Finite (ConnectedComponents _) := hmiddle
      have hhead := Chain.componentCount_le_explicit head hmiddle
      have hlast :=
        ComponentFibers.componentCount_le_add_one_of_oneComponentSplit hTU split
      omega

/-- An `m`-step split chain raises component count by at most `m`. -/
theorem Chain.componentCount_le {m : ℕ} {S T : Set X}
    (chain : Chain m S T) [Finite (ConnectedComponents T)] :
    componentCount S ≤ componentCount T + m :=
  Chain.componentCount_le_explicit chain inferInstance

/-- Exact analogue of `Chain`. -/
inductive ExactChain : (m : ℕ) → Set X → Set X → Type u
  | nil (S : Set X) : ExactChain 0 S S
  | snoc {m : ℕ} {S T U : Set X}
      (head : ExactChain m S T)
      (hTU : T ⊆ U)
      (split : ComponentFibers.ExactOneComponentSplitData hTU) :
      ExactChain (m + 1) S U

/-- Forget exactness. -/
noncomputable def ExactChain.toChain :
    ∀ {m : ℕ} {S T : Set X}, ExactChain m S T → Chain m S T
  | 0, _, _, .nil S => .nil S
  | _, _, _, .snoc head hTU split =>
      .snoc (ExactChain.toChain head) hTU split.toOneComponentSplitData

/-- A one-step exact chain. -/
noncomputable def ExactChain.singleton {S T : Set X}
    (hST : S ⊆ T) (split : ComponentFibers.ExactOneComponentSplitData hST) :
    ExactChain 1 S T := by
  simpa using ExactChain.snoc (ExactChain.nil S) hST split

/-- Concatenation of exact chains. -/
noncomputable def ExactChain.trans {m : ℕ} {S T : Set X}
    (left : ExactChain m S T) :
    ∀ {k : ℕ} {U : Set X}, ExactChain k T U → ExactChain (m + k) S U
  | 0, _, .nil _ => by simpa using left
  | _, _, .snoc head hVU split => by
      simpa [Nat.add_assoc] using
        ExactChain.snoc (ExactChain.trans left head) hVU split

/-- Exact chains inherit finiteness propagation. -/
theorem ExactChain.finite_source {m : ℕ} {S T : Set X}
    (_chain : ExactChain m S T) [Finite (ConnectedComponents T)] :
    Finite (ConnectedComponents S) :=
  _chain.toChain.finite_source

/-- Explicit exact component-count recurrence. -/
theorem ExactChain.componentCount_eq_explicit :
    ∀ {m : ℕ} {S T : Set X} (_chain : ExactChain m S T),
      Finite (ConnectedComponents T) →
      componentCount S = componentCount T + m
  | 0, _, _, .nil _, _ => by simp
  | _, _, _, .snoc head hTU split, hfinite => by
      letI : Finite (ConnectedComponents _) := hfinite
      let hmiddle : Finite (ConnectedComponents _) :=
        ComponentFibers.finite_source_of_oneComponentSplit hTU
          split.toOneComponentSplitData
      letI : Finite (ConnectedComponents _) := hmiddle
      have hhead := ExactChain.componentCount_eq_explicit head hmiddle
      have hlast :=
        ComponentFibers.componentCount_eq_add_one_of_exactOneComponentSplit hTU split
      omega

/-- An exact `m`-step chain raises component count by exactly `m`. -/
theorem ExactChain.componentCount_eq {m : ℕ} {S T : Set X}
    (chain : ExactChain m S T) [Finite (ConnectedComponents T)] :
    componentCount S = componentCount T + m :=
  ExactChain.componentCount_eq_explicit chain inferInstance

end ComponentSplitChain
end EndToEnd
end Concrete
end Lollipop

/-!
# Shared geometric and finite-component support

This module isolates low-level Euclidean facts used by both the arbitrary
upper bound and the generic lower construction.  The declarations in
`EuclideanPort` are narrow API ports: their proofs are elementary coordinate
arguments (linear equations for rays and quadratic equations for circles).
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd

open Set BigOperators
open scoped Topology

/-- Determinant and dot product in displayed coordinates. -/
def detPoint (u v : Point) : ℝ := u 0 * v 1 - u 1 * v 0

def dotPoint (u v : Point) : ℝ := u 0 * v 0 + u 1 * v 1

theorem continuous_detPoint_comp
    {X : Type*} [TopologicalSpace X] {u v : X → Point}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => detPoint (u x) (v x)) := by
  unfold detPoint
  fun_prop

theorem continuous_dotPoint_comp
    {X : Type*} [TopologicalSpace X] {u v : X → Point}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => dotPoint (u x) (v x)) := by
  unfold dotPoint
  fun_prop

@[simp] theorem detPoint_skew (u v : Point) :
    detPoint v u = -detPoint u v := by
  unfold detPoint
  ring

@[simp] theorem dotPoint_comm (u v : Point) :
    dotPoint v u = dotPoint u v := by
  unfold dotPoint
  ring

/-- Primitive crossing sets. -/
def cc (L M : Lollipop) : Set Point := L.circle ∩ M.circle
def cr (L M : Lollipop) : Set Point := L.circle ∩ M.stem
def rc (L M : Lollipop) : Set Point := L.stem ∩ M.circle
def rr (L M : Lollipop) : Set Point := L.stem ∩ M.stem

def pairCrossingSet (L M : Lollipop) : Set Point := L.carrier ∩ M.carrier

def pairCrossingCount (L M : Lollipop) : ℕ :=
  (pairCrossingSet L M).ncard

/-- Finite crossing sum for an arrangement.  For generic arrangements this is
the ordinary crossing count used in the Euler face formula. -/
def totalCrossingsNat {n : ℕ} (A : Arrangement n) : ℕ :=
  ∑ p ∈ Lollipop.pairFinset n, pairCrossingCount (A p.1) (A p.2)

/-- The bundled Euclidean sphere underlying a concrete lollipop circle. -/
def concreteSphere (L : Lollipop) : EuclideanGeometry.Sphere Point where
  center := L.center
  radius := L.radius

/-- The supporting affine line of a concrete lollipop stem. -/
def stemLine (L : Lollipop) : AffineSubspace ℝ Point :=
  line[ℝ, L.center, L.center + L.radial]

/-- The concrete point space has finrank two. -/
theorem point_finrank : Module.finrank ℝ Point = 2 := by
  simp [Point]

/-- A stem point lies on the stem's supporting affine line. -/
theorem mem_stemLine_of_mem_stem
    {L : Lollipop} {x : Point} (hx : x ∈ L.stem) :
    x ∈ stemLine L := by
  rcases hx with ⟨t, _ht, rfl⟩
  have hmk :
      stemLine L =
        AffineSubspace.mk' L.center (ℝ ∙ L.radial) := by
    rw [stemLine]
    rw [← AffineSubspace.mk'_eq (left_mem_affineSpan_pair ℝ L.center (L.center + L.radial))]
    rw [direction_affineSpan, vectorSpan_pair_rev]
    simp [vsub_eq_sub]
  rw [hmk, AffineSubspace.mem_mk']
  simpa [vsub_eq_sub] using
    Submodule.smul_mem (ℝ ∙ L.radial) t
      (Submodule.mem_span_singleton_self L.radial)

theorem finite_connectedComponents_of_finite_set
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : S.Finite) :
    Finite (ConnectedComponents S) := by
  haveI : Finite S := hS.to_subtype
  exact Finite.of_surjective ConnectedComponents.mk
    ConnectedComponents.surjective_coe

/-- A singleton has exactly one connected component. -/
theorem componentCount_singleton
    {X : Type*} [TopologicalSpace X] (p : X) :
    componentCount ({p} : Set X) = 1 := by
  haveI : Finite (ConnectedComponents ({p} : Set X)) :=
    finite_connectedComponents_of_finite_set (finite_singleton p)
  haveI : Subsingleton (ConnectedComponents ({p} : Set X)) := by
    refine ⟨?_⟩
    intro q r
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe r
    have hxy : x = y := by
      apply Subtype.ext
      have hx : x.1 = p := Set.mem_singleton_iff.mp x.property
      have hy : y.1 = p := Set.mem_singleton_iff.mp y.property
      exact hx.trans hy.symm
    exact congrArg ConnectedComponents.mk hxy
  unfold componentCount
  have hcard : Nat.card (ConnectedComponents ({p} : Set X)) ≤ 1 :=
    (Finite.card_le_one_iff_subsingleton).2 inferInstance
  haveI : Nonempty (ConnectedComponents ({p} : Set X)) :=
    ConnectedComponents.nonempty_iff_nonempty.mpr ⟨⟨p, by simp⟩⟩
  have hpos : 0 < Nat.card (ConnectedComponents ({p} : Set X)) :=
    Nat.card_pos
  omega

theorem finite_of_forall_mem_eq_left_or_right
    {α : Type*} {s : Set α}
    (h :
      ∀ ⦃a b x : α⦄, a ∈ s → b ∈ s → x ∈ s → a ≠ b →
        x = a ∨ x = b) :
    s.Finite := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact finite_empty
  · by_cases hsingle : ∀ x ∈ s, x = a
    · exact (finite_singleton a).subset (by
        intro x hx
        simp [hsingle x hx])
    · push Not at hsingle
      rcases hsingle with ⟨b, hb, hba⟩
      exact ((finite_singleton b).insert a).subset (by
        intro x hx
        rcases h ha hb hx hba.symm with hx_eq | hx_eq
        · simp [hx_eq]
        · simp [hx_eq])

theorem ncard_le_two_of_forall_mem_eq_left_or_right
    {α : Type*} {s : Set α}
    (h :
      ∀ ⦃a b x : α⦄, a ∈ s → b ∈ s → x ∈ s → a ≠ b →
        x = a ∨ x = b) :
    s.ncard ≤ 2 := by
  classical
  have hs : s.Finite := finite_of_forall_mem_eq_left_or_right h
  by_contra hle
  have hlt : 2 < s.ncard := Nat.lt_of_not_ge hle
  rcases (Set.two_lt_ncard_iff hs).1 hlt with
    ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  rcases h ha hb hc hab with hc_eq | hc_eq
  · exact hac hc_eq.symm
  · exact hbc hc_eq.symm

theorem componentCount_union_singleton_sub_one_le_one
    {X : Type*} [TopologicalSpace X] {S : Set X} {a : X}
    (hS : IsConnected S) :
    componentCount (S ∪ {a}) - 1 ≤ 1 := by
  let U : Set X := S ∪ {a}
  let base : U := ⟨hS.nonempty.some, Or.inl hS.nonempty.some_mem⟩
  let apex : U := ⟨a, Or.inr rfl⟩
  let f : Option Unit → ConnectedComponents U := fun o =>
    match o with
    | none => ConnectedComponents.mk apex
    | some _ => ConnectedComponents.mk base
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases u.property with huS | hua
    · refine ⟨some (), ?_⟩
      dsimp [f]
      rw [ConnectedComponents.coe_eq_coe]
      apply connectedComponent_eq_iff_mem.2
      let SU : Set U := {z | (z : X) ∈ S}
      have hSU_conn : IsConnected SU := by
        let incl : S → U := fun z => ⟨z, Or.inl z.property⟩
        haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
        have hrange : Set.range incl = SU := by
          ext z
          constructor
          · rintro ⟨w, rfl⟩
            exact w.property
          · intro hz
            exact ⟨⟨z, hz⟩, rfl⟩
        rw [← hrange]
        exact isConnected_range (by continuity : Continuous incl)
      have hbase : base ∈ SU := hS.nonempty.some_mem
      have hu : u ∈ SU := huS
      exact hSU_conn.subset_connectedComponent hu hbase
    · refine ⟨none, ?_⟩
      dsimp [f]
      congr
      ext
      have hu_eq : (u : X) = a := by simpa using hua
      exact hu_eq.symm
  haveI : Finite (ConnectedComponents U) := Finite.of_surjective f hsurj
  have hcard : Nat.card (ConnectedComponents U) ≤ Nat.card (Option Unit) :=
    Nat.card_le_card_of_surjective f hsurj
  unfold componentCount
  dsimp [U] at hcard
  have hopt : Nat.card (Option Unit) = 2 := by
    simp
  omega

theorem finite_connectedComponents_union_singleton_of_connected
    {X : Type*} [TopologicalSpace X] {S : Set X} {a : X}
    (hS : IsConnected S) :
    Finite (ConnectedComponents ((S ∪ {a}) : Set X)) := by
  let U : Set X := S ∪ {a}
  let base : U := ⟨hS.nonempty.some, Or.inl hS.nonempty.some_mem⟩
  let apex : U := ⟨a, Or.inr rfl⟩
  let f : Option Unit → ConnectedComponents U := fun o =>
    match o with
    | none => ConnectedComponents.mk apex
    | some _ => ConnectedComponents.mk base
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases u.property with huS | hua
    · refine ⟨some (), ?_⟩
      dsimp [f]
      rw [ConnectedComponents.coe_eq_coe]
      apply connectedComponent_eq_iff_mem.2
      let SU : Set U := {z | (z : X) ∈ S}
      have hSU_conn : IsConnected SU := by
        let incl : S → U := fun z => ⟨z, Or.inl z.property⟩
        haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
        have hrange : Set.range incl = SU := by
          ext z
          constructor
          · rintro ⟨w, rfl⟩
            exact w.property
          · intro hz
            exact ⟨⟨z, hz⟩, rfl⟩
        rw [← hrange]
        exact isConnected_range (by continuity : Continuous incl)
      have hbase : base ∈ SU := hS.nonempty.some_mem
      have hu : u ∈ SU := huS
      exact hSU_conn.subset_connectedComponent hu hbase
    · refine ⟨none, ?_⟩
      dsimp [f]
      congr
      ext
      have hu_eq : (u : X) = a := by simpa using hua
      exact hu_eq.symm
  exact Finite.of_surjective f hsurj

theorem finite_connectedComponents_finiteLift_union_infinity
    {S : Set Point} (hS : S.Finite) :
    Finite (ConnectedComponents ((finiteLift S ∪ {infinity}) : Set Sphere2)) := by
  exact finite_connectedComponents_of_finite_set
    ((hS.image finitePoint).union (finite_singleton infinity))

theorem component_excess_union_infinity_le_one
    {S : Set Sphere2} (hS : IsConnected S) :
    componentCount (S ∪ {infinity}) - 1 ≤ 1 :=
  componentCount_union_singleton_sub_one_le_one hS

theorem concreteSphere_ne_of_circle_ne
    {L M : Lollipop} (hcircle : L.circle ≠ M.circle) :
    concreteSphere L ≠ concreteSphere M := by
  intro hsphere
  apply hcircle
  rw [L.circle_eq_sphere, M.circle_eq_sphere]
  simpa [concreteSphere] using
    congrArg (fun s : EuclideanGeometry.Sphere Point => (s : Set Point)) hsphere

theorem eq_or_eq_of_mem_cc_of_two_witnesses
    {L M : Lollipop}
    (hsphere : concreteSphere L ≠ concreteSphere M)
    {p₁ p₂ p : Point}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ cc L M)
    (hp₂ : p₂ ∈ cc L M)
    (hp : p ∈ cc L M) :
    p = p₁ ∨ p = p₂ := by
  exact
    EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := Point) (P := Point)
      (s₁ := concreteSphere L)
      (s₂ := concreteSphere M)
      point_finrank hsphere hp₁₂ hp₁.1 hp₂.1 hp.1 hp₁.2 hp₂.2 hp.2

theorem finite_circle_intersection_of_ne
    {L M : Lollipop} (hcircle : L.circle ≠ M.circle) :
    (cc L M).Finite := by
  have hsphere : concreteSphere L ≠ concreteSphere M :=
    concreteSphere_ne_of_circle_ne hcircle
  apply finite_of_forall_mem_eq_left_or_right
  intro a b x ha hb hx hab
  exact eq_or_eq_of_mem_cc_of_two_witnesses hsphere hab ha hb hx

theorem circle_intersection_ncard_le_two
    (L M : Lollipop) (hcircle : L.circle ≠ M.circle) :
    (cc L M).ncard ≤ 2 := by
  have hsphere : concreteSphere L ≠ concreteSphere M :=
    concreteSphere_ne_of_circle_ne hcircle
  apply ncard_le_two_of_forall_mem_eq_left_or_right
  intro a b x ha hb hx hab
  exact eq_or_eq_of_mem_cc_of_two_witnesses hsphere hab ha hb hx

theorem eq_or_eq_of_mem_sphere_of_mem_stemLine_of_two_witnesses
    {s : EuclideanGeometry.Sphere Point} {L : Lollipop}
    {p₁ p₂ p : Point}
    (hp₁₂ : p₁ ≠ p₂)
    (hp₁_sphere : p₁ ∈ s)
    (hp₂_sphere : p₂ ∈ s)
    (hp_sphere : p ∈ s)
    (hp₁_line : p₁ ∈ stemLine L)
    (hp₂_line : p₂ ∈ stemLine L)
    (hp_line : p ∈ stemLine L) :
    p = p₁ ∨ p = p₂ := by
  have hline : line[ℝ, p₁, p₂] = stemLine L :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁_line hp₂_line hp₁₂
  have hp_line_pair : p ∈ line[ℝ, p₁, p₂] := by
    rwa [hline]
  have hp₂_cases :
      p₂ = p₁ ∨ p₂ = s.secondInter p₁ (p₂ -ᵥ p₁) := by
    exact
      ((s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
        hp₁_sphere (right_mem_affineSpan_pair ℝ p₁ p₂)).2 hp₂_sphere)
  have hsecond : s.secondInter p₁ (p₂ -ᵥ p₁) = p₂ := by
    rcases hp₂_cases with hp₂_eq | hp₂_eq
    · exact False.elim (hp₁₂ hp₂_eq.symm)
    · exact hp₂_eq.symm
  have hp_cases : p = p₁ ∨ p = s.secondInter p₁ (p₂ -ᵥ p₁) := by
    exact
      ((s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
        hp₁_sphere hp_line_pair).2 hp_sphere)
  rcases hp_cases with hp_eq | hp_eq
  · exact Or.inl hp_eq
  · exact Or.inr (hp_eq.trans hsecond)

theorem finite_circle_ray_intersection (L M : Lollipop) :
    (cr L M).Finite := by
  apply finite_of_forall_mem_eq_left_or_right
  intro a b x ha hb hx hab
  exact eq_or_eq_of_mem_sphere_of_mem_stemLine_of_two_witnesses
    (s := concreteSphere L) (L := M) hab
    ha.1 hb.1 hx.1
    (mem_stemLine_of_mem_stem ha.2)
    (mem_stemLine_of_mem_stem hb.2)
    (mem_stemLine_of_mem_stem hx.2)

theorem circle_ray_intersection_ncard_le_two (L M : Lollipop) :
    (cr L M).ncard ≤ 2 := by
  apply ncard_le_two_of_forall_mem_eq_left_or_right
  intro a b x ha hb hx hab
  exact eq_or_eq_of_mem_sphere_of_mem_stemLine_of_two_witnesses
    (s := concreteSphere L) (L := M) hab
    ha.1 hb.1 hx.1
    (mem_stemLine_of_mem_stem ha.2)
    (mem_stemLine_of_mem_stem hb.2)
    (mem_stemLine_of_mem_stem hx.2)

theorem finite_ray_circle_intersection (L M : Lollipop) :
    (rc L M).Finite := by
  simpa [rc, cr, inter_comm] using finite_circle_ray_intersection M L

theorem totallyDisconnectedSpace_of_discrete
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    TotallyDisconnectedSpace X := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  apply subset_antisymm
  · intro y hy
    exact (isClopen_discrete ({x} : Set X)).connectedComponent_subset (by simp) hy
  · intro y hy
    simpa using hy

noncomputable def connectedComponentsEquivSelfOfTotallyDisconnected
    (X : Type*) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ConnectedComponents X ≃ X where
  toFun q := Quotient.out q
  invFun x := ConnectedComponents.mk x
  left_inv q := Quotient.out_eq q
  right_inv x := by
    have hq : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk x)) =
        ConnectedComponents.mk x :=
      Quotient.out_eq (ConnectedComponents.mk x)
    rw [ConnectedComponents.coe_eq_coe] at hq
    rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at hq
    simpa using hq

/-- A homeomorphism induces an equivalence on connected-component quotients. -/
noncomputable def connectedComponentsEquivOfHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    simp
  right_inv q := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
    simp

@[simp] theorem pairCrossingSet_decompose (L M : Lollipop) :
    pairCrossingSet L M = cc L M ∪ rc L M ∪ cr L M ∪ rr L M := by
  ext x
  simp only [pairCrossingSet, cc, cr, rc, rr, Lollipop.carrier,
    mem_inter_iff, mem_union]
  tauto

/-- Transversality predicates in coordinates. -/
def CircleCircleTransverseAt (L M : Lollipop) (x : Point) : Prop :=
  detPoint (x - L.center) (x - M.center) ≠ 0

def StemCircleTransverseAt (L M : Lollipop) (x : Point) : Prop :=
  dotPoint L.radial (x - M.center) ≠ 0

def StemStemTransverse (L M : Lollipop) : Prop :=
  detPoint L.radial M.radial ≠ 0

structure PrimitivePairwiseTransverse (L M : Lollipop) : Prop where
  cc : ∀ x, x ∈ cc L M → CircleCircleTransverseAt L M x
  cr : ∀ x, x ∈ cr L M → StemCircleTransverseAt M L x
  rc : ∀ x, x ∈ rc L M → StemCircleTransverseAt L M x
  rr : (rr L M).Nonempty → StemStemTransverse L M

/-- The hypothesis of the equality case of Proposition 2.1: any two lollipops
meet in finitely many points, and no point lies on three of them. -/
structure IsGeneric {n : ℕ} (A : Arrangement n) : Prop where
  pair_finite : ∀ i j : Fin n, i ≠ j →
    (pairCrossingSet (A i) (A j)).Finite
  no_triple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
    pairCrossingSet (A i) (A j) ∩ (A k).carrier = ∅

/-- The stem is convex. -/
theorem stem_convex (L : Lollipop) : Convex ℝ L.stem := by
  rw [L.stem_eq_image_Ici]
  have hlin : Convex ℝ ((fun t : ℝ => t • L.radial) '' Ici (1 : ℝ)) :=
    (convex_Ici (1 : ℝ)).linear_image (LinearMap.id.smulRight L.radial)
  simpa [Lollipop.stemMap, image_image, Function.comp_def] using
    hlin.translate L.center

noncomputable def finiteLiftUnionInfinityEquivOption (S : Set Point) :
    ((finiteLift S ∪ ({infinity} : Set Sphere2)) : Set Sphere2) ≃ Option S := by
  classical
  let e : S ≃ finiteLift S :=
    { toFun := fun x => ⟨finitePoint x, ⟨x, x.property, rfl⟩⟩
      invFun := fun y => by
        exact ⟨Classical.choose y.property,
          (Classical.choose_spec y.property).1⟩
      left_inv := by
        intro x
        apply Subtype.ext
        let hx : finitePoint ↑x ∈ finiteLift S := ⟨↑x, x.property, rfl⟩
        exact finitePoint_injective (Classical.choose_spec hx).2
      right_inv := by
        intro y
        rcases y with ⟨y, hy⟩
        dsimp
        rcases Classical.choose_spec hy with ⟨hx, hxy⟩
        ext
        exact hxy }
  have hdisj : Disjoint (finiteLift S) ({infinity} : Set Sphere2) := by
    rw [Set.disjoint_iff]
    intro x hx
    have hxinf : x = infinity := by simpa using hx.2
    exact False.elim (infinity_not_mem_finiteLift S (hxinf ▸ hx.1))
  let singletonToOption : S ⊕ ({infinity} : Set Sphere2) ≃ Option S :=
    { toFun := fun x =>
        match x with
        | Sum.inl s => some s
        | Sum.inr _ => none
      invFun := fun x =>
        match x with
        | none => Sum.inr ⟨infinity, rfl⟩
        | some s => Sum.inl s
      left_inv := by
        intro x
        cases x with
        | inl s => rfl
        | inr y =>
            apply congrArg Sum.inr
            ext
            simpa using y.property.symm
      right_inv := by
        intro x
        cases x <;> rfl }
  exact (Equiv.Set.union hdisj).trans
    ((Equiv.sumCongr e.symm (Equiv.refl ({infinity} : Set Sphere2))).trans
      singletonToOption)

/-- A finite set plus infinity has one component per finite point and one at
infinity. -/
theorem componentCount_finiteLift_union_infinity_sub_one
    {S : Set Point} (hS : S.Finite) :
    componentCount (finiteLift S ∪ {infinity}) - 1 = S.ncard := by
  let U : Set Sphere2 := finiteLift S ∪ {infinity}
  let eU : U ≃ Option S := finiteLiftUnionInfinityEquivOption S
  haveI : Finite S := hS.to_subtype
  haveI : Finite U := Finite.of_equiv (Option S) eU.symm
  haveI : DiscreteTopology U := inferInstance
  haveI : TotallyDisconnectedSpace U := totallyDisconnectedSpace_of_discrete
  have hcomponents : ConnectedComponents U ≃ Option S :=
    (connectedComponentsEquivSelfOfTotallyDisconnected U).trans eU
  unfold componentCount
  rw [Nat.card_congr hcomponents]
  simp [Nat.card_coe_set_eq]

theorem component_excess_of_convex_finite_chart_le_one
    {S : Set Point} (hconv : Convex ℝ S) :
    componentCount (finiteLift S ∪ {infinity}) - 1 ≤ 1 := by
  by_cases hne : S.Nonempty
  · have hconn : IsConnected (finiteLift S) :=
      (hconv.isConnected hne).image finitePoint OnePoint.continuous_coe.continuousOn
    exact component_excess_union_infinity_le_one hconn
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hfinite : S.Finite := by simp [hempty]
    rw [componentCount_finiteLift_union_infinity_sub_one hfinite]
    simp [hempty]

/-- Compactified pair intersection is the finite-chart pair crossing set
together with infinity. -/
theorem hatPairIntersection_eq_finiteLift_pairCrossingSet_union_infinity
    (L M : Lollipop) :
    hatPairIntersection L M = finiteLift (pairCrossingSet L M) ∪ {infinity} := by
  ext z
  cases z using OnePoint.rec with
  | infty =>
      change infinity ∈ hatPairIntersection L M ↔
        infinity ∈ finiteLift (pairCrossingSet L M) ∪ {infinity}
      simp
  | coe x =>
      change finitePoint x ∈ hatPairIntersection L M ↔
        finitePoint x ∈ finiteLift (pairCrossingSet L M) ∪ {infinity}
      simp [hatPairIntersection, hatCarrier, pairCrossingSet]

/-- When an ordinary pair crossing set is finite, the robust component-excess
definition reduces to the ordinary finite crossing count. -/
theorem pairExcessNat_eq_pairCrossingCount_of_finite
    {L M : Lollipop} (hfinite : (pairCrossingSet L M).Finite) :
    pairExcessNat L M = pairCrossingCount L M := by
  rw [pairExcessNat,
    hatPairIntersection_eq_finiteLift_pairCrossingSet_union_infinity,
    componentCount_finiteLift_union_infinity_sub_one hfinite]
  rfl

namespace EuclideanPort

/-- Two distinct planar circles meet in at most two points; equal circles form
one connected primitive component. -/
theorem circle_circle_components_le_two (L M : Lollipop) :
    componentCount (finiteLift (cc L M) ∪ {infinity}) - 1 ≤ 2 := by
  by_cases hsame : L.circle = M.circle
  · have hconn : IsConnected (finiteLift (cc L M)) := by
      simpa [cc, hsame, finiteLift] using
        L.isConnected_circle.image finitePoint OnePoint.continuous_coe.continuousOn
    exact (component_excess_union_infinity_le_one hconn).trans (by norm_num)
  · have hfinite : (cc L M).Finite := by
      exact finite_circle_intersection_of_ne hsame
    have hcard : (cc L M).ncard ≤ 2 :=
      circle_intersection_ncard_le_two L M hsame
    rw [componentCount_finiteLift_union_infinity_sub_one hfinite]
    exact hcard

/-- A circle and a radial ray meet in at most two connected components. -/
theorem circle_ray_components_le_two (L M : Lollipop) :
    componentCount (finiteLift (cr L M) ∪ {infinity}) - 1 ≤ 2 := by
  have hfinite : (cr L M).Finite :=
    finite_circle_ray_intersection L M
  have hcard : (cr L M).ncard ≤ 2 :=
    circle_ray_intersection_ncard_le_two L M
  rw [componentCount_finiteLift_union_infinity_sub_one hfinite]
  exact hcard

/-- Symmetric mixed bound. -/
theorem ray_circle_components_le_two (L M : Lollipop) :
    componentCount (finiteLift (rc L M) ∪ {infinity}) - 1 ≤ 2 := by
  simpa [rc, cr, inter_comm] using circle_ray_components_le_two M L

/-- Two rays have at most one finite connected component after removing the
common infinity component, including overlapping collinear rays. -/
theorem ray_ray_components_le_one (L M : Lollipop) :
    componentCount (finiteLift (rr L M) ∪ {infinity}) - 1 ≤ 1 := by
  have hconv : Convex ℝ (rr L M) := (stem_convex L).inter (stem_convex M)
  exact component_excess_of_convex_finite_chart_le_one hconv

end EuclideanPort

/-- Components of a finite union of sets with a common point are bounded by
the sum of the non-base components of the pieces. -/
theorem componentCount_iUnion_sub_one_le_sum_sub_one
    {ι X : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    {S : ι → Set X} (p : X) (hp : ∀ i, p ∈ S i)
    [∀ i, Finite (ConnectedComponents (S i))] :
    componentCount (⋃ i, S i) - 1 ≤
      ∑ i : ι, (componentCount (S i) - 1) := by
  classical
  let U : Set X := ⋃ i, S i
  let i0 : ι := Classical.choice inferInstance
  let incl (i : ι) : S i → U :=
    fun x => ⟨x.1, Set.mem_iUnion_of_mem i x.2⟩
  have hincl (i : ι) : Continuous (incl i) := by
    dsimp [incl]
    continuity
  let componentMap (i : ι) :
      ConnectedComponents (S i) → ConnectedComponents U :=
    (hincl i).connectedComponentsMap
  let base (i : ι) : ConnectedComponents (S i) :=
    ConnectedComponents.mk (⟨p, hp i⟩ : S i)
  let baseU : ConnectedComponents U :=
    ConnectedComponents.mk
      (⟨p, Set.mem_iUnion_of_mem i0 (hp i0)⟩ : U)
  let Labels : Type _ :=
    Option (Σ i : ι, {q : ConnectedComponents (S i) // q ≠ base i})
  let labelComponent : Labels → ConnectedComponents U
    | none => baseU
    | some x => componentMap x.1 x.2.1
  have hmap_mk (i : ι) (x : S i) :
      componentMap i (ConnectedComponents.mk x) =
        ConnectedComponents.mk (incl i x) := by
    simp [componentMap]
  have hbase_map (i : ι) :
      componentMap i (base i) = baseU := by
    change componentMap i (ConnectedComponents.mk (⟨p, hp i⟩ : S i)) = baseU
    rw [hmap_mk i (⟨p, hp i⟩ : S i)]
  have hsurj : Function.Surjective labelComponent := by
    intro q
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases Set.mem_iUnion.mp u.property with ⟨i, hui⟩
    let ui : S i := ⟨u.1, hui⟩
    let qi : ConnectedComponents (S i) := ConnectedComponents.mk ui
    by_cases hbase : qi = base i
    · refine ⟨none, ?_⟩
      dsimp [labelComponent]
      have hq : componentMap i qi = ConnectedComponents.mk u := by
        simpa [ui, incl] using hmap_mk i ui
      rw [← hq, hbase, hbase_map i]
    · refine ⟨some ⟨i, ⟨qi, hbase⟩⟩, ?_⟩
      dsimp [labelComponent]
      simpa [ui, incl] using hmap_mk i ui
  haveI : Finite Labels := by
    dsimp [Labels]
    infer_instance
  have hcard :
      componentCount U ≤ Nat.card Labels := by
    haveI : Finite (ConnectedComponents U) :=
      Finite.of_surjective labelComponent hsurj
    exact Nat.card_le_card_of_surjective labelComponent hsurj
  have hnonbase (i : ι) :
      Nat.card {q : ConnectedComponents (S i) // q ≠ base i} ≤
        componentCount (S i) - 1 := by
    have hlt :
        Nat.card {q : ConnectedComponents (S i) // q ≠ base i} <
          Nat.card (ConnectedComponents (S i)) :=
      Finite.card_subtype_lt (p := fun q : ConnectedComponents (S i) =>
        q ≠ base i) (x := base i) (by simp)
    unfold componentCount
    omega
  have hlabels :
      Nat.card Labels ≤
        (∑ i : ι, (componentCount (S i) - 1)) + 1 := by
    dsimp [Labels]
    rw [Finite.card_option, Nat.card_sigma]
    gcongr with i
    exact hnonbase i
  unfold componentCount at hcard
  dsimp [U] at hcard
  exact Nat.sub_le_iff_le_add.2 (le_trans hcard hlabels)

/-- A finite union of sets with component-finite members has component-finite
union. -/
theorem finite_connectedComponents_iUnion
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {S : ι → Set X}
    [∀ i, Finite (ConnectedComponents (S i))] :
    Finite (ConnectedComponents (⋃ i, S i)) := by
  classical
  let U : Set X := ⋃ i, S i
  let incl (i : ι) : S i → U :=
    fun x => ⟨x.1, Set.mem_iUnion_of_mem i x.2⟩
  have hincl (i : ι) : Continuous (incl i) := by
    dsimp [incl]
    continuity
  let componentMap (i : ι) :
      ConnectedComponents (S i) → ConnectedComponents U :=
    (hincl i).connectedComponentsMap
  let labelComponent :
      (Σ i : ι, ConnectedComponents (S i)) → ConnectedComponents U :=
    fun x => componentMap x.1 x.2
  have hmap_mk (i : ι) (x : S i) :
      componentMap i (ConnectedComponents.mk x) =
        ConnectedComponents.mk (incl i x) := by
    simp [componentMap]
  have hsurj : Function.Surjective labelComponent := by
    intro q
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases Set.mem_iUnion.mp u.property with ⟨i, hui⟩
    let ui : S i := ⟨u.1, hui⟩
    refine ⟨⟨i, ConnectedComponents.mk ui⟩, ?_⟩
    dsimp [labelComponent]
    simpa [ui, incl] using hmap_mk i ui
  exact Finite.of_surjective labelComponent hsurj

/-- A finite pointed union.  The singleton makes the empty-index case uniform. -/
def pointedFinsetUnion {ι X : Type*} (p : X) (s : Finset ι)
    (S : ι → Set X) : Set X :=
  {p} ∪ ⋃ i : {i // i ∈ s}, S i.1

@[simp] theorem mem_pointedFinsetUnion_base
    {ι X : Type*} (p : X) (s : Finset ι) (S : ι → Set X) :
    p ∈ pointedFinsetUnion p s S := by
  simp [pointedFinsetUnion]

theorem mem_pointedFinsetUnion_iff
    {ι X : Type*} (p z : X) (s : Finset ι) (S : ι → Set X) :
    z ∈ pointedFinsetUnion p s S ↔
      z = p ∨ ∃ i ∈ s, z ∈ S i := by
  constructor
  · intro hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      exact Or.inr ⟨i.1, i.2, hi⟩
  · rintro (rfl | ⟨i, hi, hz⟩)
    · simp [pointedFinsetUnion]
    · exact Or.inr (Set.mem_iUnion_of_mem ⟨i, hi⟩ hz)

/-- Component excess is subadditive for a finite pointed union whose members
all contain the chosen point. -/
theorem componentCount_pointedFinsetUnion_sub_one_le_sum_sub_one
    {ι X : Type*} [TopologicalSpace X] (p : X) (s : Finset ι)
    (S : ι → Set X)
    (hp : ∀ i ∈ s, p ∈ S i)
    (hfinite : ∀ i ∈ s, Finite (ConnectedComponents (S i))) :
    componentCount (pointedFinsetUnion p s S) - 1 ≤
      ∑ i ∈ s, (componentCount (S i) - 1) := by
  classical
  let Idx := {i // i ∈ s}
  let T : Option Idx → Set X
    | none => {p}
    | some i => S i.1
  have hsingleton :
      componentCount ({p} : Set X) - 1 = 0 := by
    haveI : Finite (ConnectedComponents ({p} : Set X)) :=
      finite_connectedComponents_of_finite_set (finite_singleton p)
    haveI : Subsingleton (ConnectedComponents ({p} : Set X)) := by
      refine ⟨?_⟩
      intro q r
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe r
      have hxy : x = y := by
        apply Subtype.ext
        have hx : x.1 = p := Set.mem_singleton_iff.mp x.property
        have hy : y.1 = p := Set.mem_singleton_iff.mp y.property
        exact hx.trans hy.symm
      exact congrArg ConnectedComponents.mk hxy
    unfold componentCount
    have hcard : Nat.card (ConnectedComponents ({p} : Set X)) ≤ 1 := by
      exact (Finite.card_le_one_iff_subsingleton).2 inferInstance
    haveI : Nonempty (ConnectedComponents ({p} : Set X)) :=
      ConnectedComponents.nonempty_iff_nonempty.mpr ⟨⟨p, by simp⟩⟩
    have hpos : 0 < Nat.card (ConnectedComponents ({p} : Set X)) :=
      Nat.card_pos
    omega
  have hTfinite : ∀ o : Option Idx,
      Finite (ConnectedComponents (T o)) := by
    intro o
    cases o with
    | none =>
        dsimp [T]
        exact finite_connectedComponents_of_finite_set (finite_singleton p)
    | some i =>
        dsimp [T]
        exact hfinite i.1 i.2
  haveI (o : Option Idx) : Finite (ConnectedComponents (T o)) :=
    hTfinite o
  have hpoint : ∀ o : Option Idx, p ∈ T o := by
    intro o
    cases o with
    | none => simp [T]
    | some i =>
        dsimp [T]
        exact hp i.1 i.2
  have hunion_eq :
      pointedFinsetUnion p s S = ⋃ o : Option Idx, T o := by
    ext z
    constructor
    · intro hz
      rcases (mem_pointedFinsetUnion_iff p z s S).1 hz with hz | hz
      · exact Set.mem_iUnion_of_mem (none : Option Idx) (by simpa [T] using hz)
      · rcases hz with ⟨i, hi, hzS⟩
        exact Set.mem_iUnion_of_mem (some (⟨i, hi⟩ : Idx)) hzS
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨o, ho⟩
      cases o with
      | none =>
          apply (mem_pointedFinsetUnion_iff p z s S).2
          exact Or.inl (by simpa [T] using ho)
      | some i =>
          apply (mem_pointedFinsetUnion_iff p z s S).2
          exact Or.inr ⟨i.1, i.2, by simpa [T] using ho⟩
  have hbound :
      componentCount (⋃ o : Option Idx, T o) - 1 ≤
        ∑ o : Option Idx, (componentCount (T o) - 1) :=
    componentCount_iUnion_sub_one_le_sum_sub_one p hpoint
  rw [hunion_eq]
  refine hbound.trans ?_
  rw [Fintype.sum_option, hsingleton, zero_add]
  exact le_of_eq (by
    simpa [Idx, T] using
      (Finset.sum_attach (s := s)
        (f := fun i => componentCount (S i) - 1)))

end EndToEnd
end Concrete
end Lollipop

/-!
# Insertion bookkeeping for the concrete endpoint

This module records the set-level append operation and connects split-chain
component estimates to the actual `regionCount` of lollipop arrangements.
It is deliberately independent of the untrusted Jordan-curve draft code.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace Insertion

open Set

/-- Append one lollipop to a finite arrangement. -/
def snocArrangement {n : ℕ} (A : Arrangement n) (L : Lollipop) :
    Arrangement (n + 1) :=
  fun i => if h : i.1 < n then A ⟨i.1, h⟩ else L

@[simp] theorem snocArrangement_castSucc {n : ℕ}
    (A : Arrangement n) (L : Lollipop) (i : Fin n) :
    snocArrangement A L i.castSucc = A i := by
  simp [snocArrangement, i.2]

@[simp] theorem snocArrangement_last {n : ℕ}
    (A : Arrangement n) (L : Lollipop) :
    snocArrangement A L (Fin.last n) = L := by
  simp [snocArrangement]

/-- An index of `Fin (n+1)` which is not below `n` is the last index. -/
theorem fin_eq_last_of_not_lt {n : ℕ} {i : Fin (n + 1)}
    (hi : ¬ i.1 < n) : i = Fin.last n := by
  apply Fin.ext
  simp only [Fin.val_last]
  omega

/-- Appending a lollipop adds exactly its carrier to the occupied set. -/
theorem occupied_snocArrangement {n : ℕ}
    (A : Arrangement n) (L : Lollipop) :
    occupied (snocArrangement A L) = occupied A ∪ L.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_occupied_iff.mp hx
    by_cases hlt : i.1 < n
    · apply Or.inl
      apply mem_occupied_iff.mpr
      refine ⟨⟨i.1, hlt⟩, ?_⟩
      simpa [snocArrangement, hlt] using hi
    · apply Or.inr
      have hieq : i = Fin.last n := fin_eq_last_of_not_lt hlt
      subst i
      simpa using hi
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_occupied_iff.mp hx
      apply mem_occupied_iff.mpr
      exact ⟨i.castSucc, by simpa using hi⟩
    · apply mem_occupied_iff.mpr
      exact ⟨Fin.last n, by simpa using hx⟩

/-- Region count after an append is component count of the complement of the
old occupied carrier union the inserted carrier. -/
theorem regionCount_snoc_eq_componentCount_union_compl
    {n : ℕ} (A : Arrangement n) (L : Lollipop) :
    regionCount (snocArrangement A L) =
      componentCount ((occupied A ∪ L.carrier)ᶜ) := by
  rw [regionCount_eq_componentCount_compl, occupied_snocArrangement]

/-- `FreeSpace A` is the ordinary occupied complement, with the equivalent
predicate made explicit. -/
def freeSpaceHomeomorphOccupiedCompl {n : ℕ} (A : Arrangement n) :
    FreeSpace A ≃ₜ (((occupied A : Set Point)ᶜ) : Set Point) :=
  Homeomorph.setCongr (by
    ext x
    rfl)

/-- Component quotients are invariant under the complement-predicate
homeomorphism. -/
noncomputable def freeSpaceComponentsEquivOccupiedCompl {n : ℕ}
    (A : Arrangement n) :
    ConnectedComponents (FreeSpace A) ≃
      ConnectedComponents (((occupied A : Set Point)ᶜ) : Set Point) :=
  connectedComponentsEquivOfHomeomorph
    (freeSpaceHomeomorphOccupiedCompl A)

/-- Finiteness transfer from `FreeSpace A` to the ordinary occupied
complement subtype. -/
theorem finite_occupiedCompl_of_freeSpace {n : ℕ} (A : Arrangement n)
    [Finite (ConnectedComponents (FreeSpace A))] :
    Finite (ConnectedComponents
      (((occupied A : Set Point)ᶜ) : Set Point)) :=
  Finite.of_equiv _ (freeSpaceComponentsEquivOccupiedCompl A)

/-- The appended free space is homeomorphic to the complement of the union of
the old occupied set with the inserted carrier. -/
def freeSpaceSnocHomeomorphUnionCompl {n : ℕ}
    (A : Arrangement n) (L : Lollipop) :
    FreeSpace (snocArrangement A L) ≃ₜ
      ((((occupied A : Set Point) ∪ L.carrier)ᶜ) : Set Point) :=
  (freeSpaceHomeomorphOccupiedCompl (snocArrangement A L)).trans
    (Homeomorph.setCongr (by
      rw [occupied_snocArrangement]))

/-- Component quotient equivalence for the appended free space. -/
noncomputable def freeSpaceSnocComponentsEquivUnionCompl {n : ℕ}
    (A : Arrangement n) (L : Lollipop) :
    ConnectedComponents (FreeSpace (snocArrangement A L)) ≃
      ConnectedComponents
        ((((occupied A : Set Point) ∪ L.carrier)ᶜ) : Set Point) :=
  connectedComponentsEquivOfHomeomorph
    (freeSpaceSnocHomeomorphUnionCompl A L)

/-- A finite chain of one-component splits for one insertion.  It runs from
the new complement to the old complement. -/
structure InsertionSplitChain {n : ℕ}
    (A : Arrangement n) (L : Lollipop) where
  edgeCount : ℕ
  chain : ComponentSplitChain.Chain edgeCount
    ((occupied A ∪ L.carrier)ᶜ) ((occupied A)ᶜ)

/-- Exact version of `InsertionSplitChain`. -/
structure ExactInsertionSplitChain {n : ℕ}
    (A : Arrangement n) (L : Lollipop) where
  edgeCount : ℕ
  chain : ComponentSplitChain.ExactChain edgeCount
    ((occupied A ∪ L.carrier)ᶜ) ((occupied A)ᶜ)

/-- Exact insertion chains can be used as bounded insertion chains. -/
def ExactInsertionSplitChain.toInsertionSplitChain
    {n : ℕ} {A : Arrangement n} {L : Lollipop}
    (h : ExactInsertionSplitChain A L) : InsertionSplitChain A L where
  edgeCount := h.edgeCount
  chain := h.chain.toChain

/-- Finiteness of old complement components propagates through a split-chain
insertion. -/
theorem finite_newComponents_of_insertionSplitChain
    {n : ℕ} {A : Arrangement n} {L : Lollipop}
    [Finite (ConnectedComponents (FreeSpace A))]
    (h : InsertionSplitChain A L) :
    Finite (ConnectedComponents
      (FreeSpace (snocArrangement A L))) := by
  haveI : Finite
      (ConnectedComponents (((occupied A : Set Point)ᶜ) : Set Point)) :=
    finite_occupiedCompl_of_freeSpace A
  have hnew : Finite
      (ConnectedComponents
        ((((occupied A : Set Point) ∪ L.carrier)ᶜ) : Set Point)) :=
    h.chain.finite_source
  exact Finite.of_equiv _
    (freeSpaceSnocComponentsEquivUnionCompl A L).symm

/-- A bounded split-chain insertion raises region count by at most the chain
length. -/
theorem regionCount_snoc_le_add_edgeCount
    {n : ℕ} {A : Arrangement n} {L : Lollipop}
    [Finite (ConnectedComponents (FreeSpace A))]
    (h : InsertionSplitChain A L) :
    regionCount (snocArrangement A L) ≤ regionCount A + h.edgeCount := by
  haveI : Finite
      (ConnectedComponents (((occupied A : Set Point)ᶜ) : Set Point)) :=
    finite_occupiedCompl_of_freeSpace A
  rw [regionCount_snoc_eq_componentCount_union_compl,
    regionCount_eq_componentCount_compl A]
  exact h.chain.componentCount_le

/-- An exact split-chain insertion gives the exact region-count increment. -/
theorem regionCount_snoc_eq_add_edgeCount
    {n : ℕ} {A : Arrangement n} {L : Lollipop}
    [Finite (ConnectedComponents (FreeSpace A))]
    (h : ExactInsertionSplitChain A L) :
    regionCount (snocArrangement A L) = regionCount A + h.edgeCount := by
  haveI : Finite
      (ConnectedComponents (((occupied A : Set Point)ᶜ) : Set Point)) :=
    finite_occupiedCompl_of_freeSpace A
  rw [regionCount_snoc_eq_componentCount_union_compl,
    regionCount_eq_componentCount_compl A]
  exact h.chain.componentCount_eq

end Insertion
end EndToEnd
end Concrete
end Lollipop

/-!
# Ordered insertion reduction for the planar complement inequality

This file isolates a finite prefixArrangement reduction for the remaining planar
topology.  It does not prove the Jordan/embedded-graph step.  Instead, it
shows that local insertion bounds, or stronger split-chain data for each
insertion, imply the global arbitrary-arrangement pair-excess inequality used
by `PlanarTopologyPorts`.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace PlanarInsertion

open BigOperators

/-- Restrict a final arrangement to its first `k` natural indices. -/
def prefixArrangement {n : ℕ} (A : Arrangement n) (k : ℕ) (hk : k ≤ n) :
    Arrangement k :=
  fun i => A ⟨i.1, i.2.trans_le hk⟩

@[simp] theorem prefix_apply {n : ℕ} (A : Arrangement n)
    (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    prefixArrangement A k hk i = A ⟨i.1, i.2.trans_le hk⟩ := rfl

/-- Restricting to all `n` indices recovers the original arrangement. -/
theorem prefix_full {n : ℕ} (A : Arrangement n) :
    prefixArrangement A n le_rfl = A := by
  funext i
  apply congrArg A
  exact Fin.ext rfl

/-- The next prefixArrangement is the append of the old prefixArrangement by the new lollipop. -/
theorem prefix_succ_eq_snocArrangement {n : ℕ} (A : Arrangement n)
    {k : ℕ} (hk : k < n) :
    prefixArrangement A (k + 1) (Nat.succ_le_of_lt hk) =
      Insertion.snocArrangement
        (prefixArrangement A k (Nat.le_of_lt hk)) (A ⟨k, hk⟩) := by
  funext i
  by_cases hik : i.1 < k
  · simp [prefixArrangement, Insertion.snocArrangement, hik]
  · have hi : i = Fin.last k := Insertion.fin_eq_last_of_not_lt hik
    subst i
    simp [prefixArrangement, Insertion.snocArrangement]

/-- Finite component count for the empty prefixArrangement. -/
theorem finite_prefixComponents_zero {n : ℕ} (A : Arrangement n)
    (hk : 0 ≤ n) :
    Finite (ConnectedComponents (FreeSpace (prefixArrangement A 0 hk))) := by
  have hset : {x : Point | x ∉ occupied (prefixArrangement A 0 hk)} = Set.univ := by
    ext x
    simp [occupied_zero (prefixArrangement A 0 hk)]
  have hpre : IsPreconnected
      ({x : Point | x ∉ occupied (prefixArrangement A 0 hk)}) := by
    rw [hset]
    exact isPreconnected_univ
  haveI : PreconnectedSpace (FreeSpace (prefixArrangement A 0 hk)) :=
    Subtype.preconnectedSpace hpre
  exact .of_subsingleton

/-- Local upper-topology proposition for one fixed final arrangement. -/
def OrderedInsertionRegionBound {n : ℕ} (A : Arrangement n) : Prop :=
  ∀ (k : ℕ) (hk : k < n),
    regionCountRat
        (prefixArrangement A (k + 1) (Nat.succ_le_of_lt hk)) ≤
      regionCountRat (prefixArrangement A k (Nat.le_of_lt hk)) +
        TheoremOneManuscript.previousPairAdded (pairExcessTable A) k + 1

/-- Stronger split-chain input for one fixed final arrangement. -/
def OrderedInsertionSplitChainBound {n : ℕ} (A : Arrangement n) : Prop :=
  ∀ (k : ℕ) (hk : k < n),
    ∃ h : Insertion.InsertionSplitChain
        (prefixArrangement A k (Nat.le_of_lt hk)) (A ⟨k, hk⟩),
      (h.edgeCount : ℚ) ≤
        TheoremOneManuscript.previousPairAdded (pairExcessTable A) k + 1

/-- Split-chain data propagate finiteness through all ordered prefixes. -/
theorem finite_prefixComponents_of_orderedSplitChain
    {n : ℕ} (A : Arrangement n)
    (hsplit : OrderedInsertionSplitChainBound A) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Finite (ConnectedComponents (FreeSpace (prefixArrangement A k hk))) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact finite_prefixComponents_zero A hk
  | succ k ih =>
      intro hkSucc
      have hk : k < n := Nat.lt_of_succ_le hkSucc
      rcases hsplit k hk with ⟨hchain, _hbudget⟩
      haveI : Finite
          (ConnectedComponents
            (FreeSpace (prefixArrangement A k (Nat.le_of_lt hk)))) :=
        ih (Nat.le_of_lt hk)
      rw [prefix_succ_eq_snocArrangement A hk]
      exact Insertion.finite_newComponents_of_insertionSplitChain hchain

/-- Split-chain data with a rational edge budget imply the ordered insertion
region bound. -/
theorem orderedInsertionRegionBound_of_splitChain
    {n : ℕ} (A : Arrangement n)
    (hsplit : OrderedInsertionSplitChainBound A) :
    OrderedInsertionRegionBound A := by
  intro k hk
  rcases hsplit k hk with ⟨hchain, hbudget⟩
  haveI : Finite
      (ConnectedComponents
        (FreeSpace (prefixArrangement A k (Nat.le_of_lt hk)))) :=
    finite_prefixComponents_of_orderedSplitChain A hsplit k
      (Nat.le_of_lt hk)
  have hnat :
      regionCount (prefixArrangement A (k + 1) (Nat.succ_le_of_lt hk)) ≤
        regionCount (prefixArrangement A k (Nat.le_of_lt hk)) +
          hchain.edgeCount := by
    rw [prefix_succ_eq_snocArrangement A hk]
    exact Insertion.regionCount_snoc_le_add_edgeCount hchain
  have hq :
      regionCountRat (prefixArrangement A (k + 1) (Nat.succ_le_of_lt hk)) ≤
        regionCountRat (prefixArrangement A k (Nat.le_of_lt hk)) +
          (hchain.edgeCount : ℚ) := by
    unfold regionCountRat
    exact_mod_cast hnat
  linarith

/-- Finite induction over prefixes: local insertion inequalities bound every
prefixArrangement by the sum of all earlier-pair contributions seen so far. -/
theorem prefix_regionCountRat_le_of_orderedInsertion
    {n : ℕ} (A : Arrangement n)
    (hinsert : OrderedInsertionRegionBound A) :
    ∀ (k : ℕ) (hk : k ≤ n),
      regionCountRat (prefixArrangement A k hk) ≤
        (∑ r ∈ Finset.range k,
          TheoremOneManuscript.previousPairAdded (pairExcessTable A) r) +
          (k : ℚ) + 1 := by
  intro k
  induction k with
  | zero =>
      intro hk
      rw [regionCountRat_zero]
      simp
  | succ k ih =>
      intro hkSucc
      have hk : k < n := Nat.lt_of_succ_le hkSucc
      have hstep := hinsert k hk
      have hprev := ih (Nat.le_of_lt hk)
      calc
        regionCountRat (prefixArrangement A (Nat.succ k) hkSucc) ≤
            regionCountRat (prefixArrangement A k (Nat.le_of_lt hk)) +
              TheoremOneManuscript.previousPairAdded (pairExcessTable A) k + 1 := by
          simpa [Nat.succ_eq_add_one] using hstep
        _ ≤ ((∑ r ∈ Finset.range k,
                TheoremOneManuscript.previousPairAdded (pairExcessTable A) r) +
              (k : ℚ) + 1) +
            TheoremOneManuscript.previousPairAdded (pairExcessTable A) k + 1 := by
          gcongr
        _ = (∑ r ∈ Finset.range (Nat.succ k),
                TheoremOneManuscript.previousPairAdded (pairExcessTable A) r) +
              (Nat.succ k : ℚ) + 1 := by
          rw [Finset.sum_range_succ]
          simp [Nat.cast_succ]
          ring

/-- The local ordered insertion theorem implies the full planar complement
pair-sum upper inequality for the fixed arrangement. -/
theorem regionCountRat_le_pairSum_of_orderedInsertion
    {n : ℕ} (A : Arrangement n)
    (hinsert : OrderedInsertionRegionBound A) :
    regionCountRat A ≤
      (n : ℚ) + 1 + pairSum n (pairExcessTable A) := by
  have hprefix :=
    prefix_regionCountRat_le_of_orderedInsertion A hinsert n le_rfl
  calc
    regionCountRat A = regionCountRat (prefixArrangement A n le_rfl) := by
      rw [prefix_full]
    _ ≤ (∑ r ∈ Finset.range n,
          TheoremOneManuscript.previousPairAdded (pairExcessTable A) r) +
          (n : ℚ) + 1 := hprefix
    _ = pairSum n (pairExcessTable A) + (n : ℚ) + 1 := by
      rw [TheoremOneManuscript.sum_range_previousPairAdded_eq_pairSum]
    _ = (n : ℚ) + 1 + pairSum n (pairExcessTable A) := by
      ring

/-- Ordered insertion control implies the exact planar-topology inequality
field required by `PlanarTopologyPorts`. -/
theorem crossing_excess_le_pairSum_of_orderedInsertion
    {n : ℕ} (A : Arrangement n)
    (hinsert : OrderedInsertionRegionBound A) :
    regionCountRat A - (n : ℚ) - 1 ≤ pairSum n (pairExcessTable A) := by
  have h := regionCountRat_le_pairSum_of_orderedInsertion A hinsert
  linarith

end PlanarInsertion
end EndToEnd
end Concrete
end Lollipop

/-!
# Planar topology boundary

The concrete upper and lower endpoints need two hard planar-topology facts:

1. the arbitrary-arrangement pair-excess bound
   `regions(A) - n - 1 ≤ Σ q(Aᵢ,Aⱼ)`;
2. the generic Euler equation
   `regions(A) = crossings(A) + n + 1`.

The previous version of this file sketched these proofs using unavailable
Mathlib APIs for Alexander duality, Mayer--Vietoris, semialgebraic
triangulation, and connected-component homeomorphisms.  This file records the
same obligations as explicit concrete theorem targets.  They are not abstract
`GeometryCertificates`: every field is stated for the concrete Euclidean
lollipop model and the concrete connected-component region count.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd

open Set

/-- Remaining planar-topology theorem package for the concrete model. -/
structure PlanarTopologyPorts : Prop where
  region_components_finite :
    ∀ {n : ℕ} (A : Arrangement n),
      Finite (ConnectedComponents (FreeSpace A))
  crossing_excess_le_pairSum :
    ∀ {n : ℕ} (A : Arrangement n),
      regionCountRat A - (n : ℚ) - 1 ≤
        Lollipop.pairSum n (pairExcessTable A)
  generic_region_eq :
    ∀ {n : ℕ} {A : Arrangement n}, IsGeneric A →
      regionCountRat A = ((totalCrossingsNat A : ℕ) : ℚ) + (n : ℚ) + 1

/-- Build the planar topology port from universal split-chain insertion data.
The split chains also prove finiteness of every prefix complement. -/
def PlanarTopologyPorts.ofSplitChain
    (hsplit : ∀ {n : ℕ} (A : Arrangement n),
      PlanarInsertion.OrderedInsertionSplitChainBound A)
    (hgeneric :
      ∀ {n : ℕ} {A : Arrangement n}, IsGeneric A →
        regionCountRat A = ((totalCrossingsNat A : ℕ) : ℚ) + (n : ℚ) + 1) :
    PlanarTopologyPorts where
  region_components_finite := by
    intro n A
    have hprefix :=
      PlanarInsertion.finite_prefixComponents_of_orderedSplitChain
        A (hsplit A) n le_rfl
    rw [PlanarInsertion.prefix_full A] at hprefix
    exact hprefix
  crossing_excess_le_pairSum := by
    intro n A
    exact PlanarInsertion.crossing_excess_le_pairSum_of_orderedInsertion A
      (PlanarInsertion.orderedInsertionRegionBound_of_splitChain A (hsplit A))
  generic_region_eq := hgeneric

/-- Finiteness of concrete complement components, from the planar topology
package. -/
theorem region_components_finite (ports : PlanarTopologyPorts)
    {n : ℕ} (A : Arrangement n) :
    Finite (ConnectedComponents (FreeSpace A)) :=
  ports.region_components_finite A

/-- Rational arbitrary-arrangement bound consumed by the colored Turan backend. -/
theorem crossing_excess_le_pairSum (ports : PlanarTopologyPorts)
    {n : ℕ} (A : Arrangement n) :
    regionCountRat A - (n : ℚ) - 1 ≤
      Lollipop.pairSum n (pairExcessTable A) :=
  ports.crossing_excess_le_pairSum A

end EndToEnd
end Concrete
end Lollipop

/-!
Manuscript Proposition 2.1 (`prop:top-region`): the arbitrary-arrangement
topological region inequality, together with its generic equality clause.
-/

namespace Lollipop.Manuscript.Proposition_2_1

open Concrete Concrete.EndToEnd

def CoreStatement : Prop :=
  (forall {n : Nat} (A : Arrangement n),
      regionCountRat A - (n : Rat) - 1 <= pairSum n (pairExcessTable A)) /\
  (forall {n : Nat} {A : Arrangement n}, IsGeneric A ->
      regionCountRat A = ((totalCrossingsNat A : Nat) : Rat) + (n : Rat) + 1)

end Lollipop.Manuscript.Proposition_2_1

namespace Lollipop.Manuscript.Proposition_2_1

open Concrete Concrete.EndToEnd

/-- Conditional form: the proposition from the planar-topology package.  The
package is proved in `Lollipop.Topology.PlanarPorts`; the unconditional numbered
endpoint `proof` lives in `Proposition_2_1/Unconditional.lean`. -/
theorem proof_of_ports (ports : PlanarTopologyPorts) : CoreStatement := by
  constructor
  · intro n A
    exact ports.crossing_excess_le_pairSum A
  · intro n A hA
    exact ports.generic_region_eq hA

end Lollipop.Manuscript.Proposition_2_1
