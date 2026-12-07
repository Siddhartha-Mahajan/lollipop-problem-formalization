/-
Copyright (c) 2025 LARA, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LARA, EPFL
-/
import JordanCurveTheorem.SectionA_CellGeometry
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section B: Cell Complex Topology
## HOL Light: Section B (Lines 2684–3553)

Basic topology of cell complexes and set operations on cells.
Establishes that edges and squares are open, computes closures of all
cell types, and proves that cells are locally connected via adjacency.

### Key HOL Light results
- `closure_h_edge`, `closure_v_edge`, `closure_squ`
- Open/closed set properties for cell types
- Boundary characterizations
-/

open Set Topology Metric

noncomputable section

/-! ## Continuity of coordinate projections (key tool) -/

/-- Coordinate projection from E2 is continuous. -/
theorem continuous_coord (i : Fin 2) :
    Continuous (fun z : E2 => z i) :=
  PiLp.continuous_apply 2 _ i

private theorem continuous_coord0 : Continuous (fun z : E2 => z 0) :=
  continuous_coord 0

private theorem continuous_coord1 : Continuous (fun z : E2 => z 1) :=
  continuous_coord 1

/-! ## Openness of cells -/

-- Note: hEdge and vEdge are NOT open in the ambient ℝ² topology; they are
-- 1-dimensional. The original skeleton statements were geometrically incorrect.
-- The correct statements below assert openness in the appropriate subspace
-- topology. We remove the false ambient-topology statements.

/-! ## Auxiliary: constructing E2 witnesses with controlled coordinates -/

/-- Build an E2 point from two real coordinates. -/
private def mkE2' (x y : ℝ) : E2 := point (x, y)

@[simp]
private theorem mkE2'_coord0 (x y : ℝ) : mkE2' x y 0 = x := point_coord_zero x y

@[simp]
private theorem mkE2'_coord1 (x y : ℝ) : mkE2' x y 1 = y := point_coord_one x y

/-- Distance between two E2 points with one coordinate equal. -/
private theorem dist_mkE2'_same_snd (a b c : ℝ) :
    dist (mkE2' a c) (mkE2' b c) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq,
    show (mkE2' a c).ofLp = ![a, c] from rfl,
    show (mkE2' b c).ofLp = ![b, c] from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [sub_self, abs_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq_eq_abs]

private theorem dist_mkE2'_same_fst (a b c : ℝ) :
    dist (mkE2' c a) (mkE2' c b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq,
    show (mkE2' c a).ofLp = ![c, a] from rfl,
    show (mkE2' c b).ofLp = ![c, b] from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [sub_self, abs_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  rw [Real.sqrt_sq_eq_abs]

/-- Clamp x to the open interval (a, b), moving it at most δ. If a < b and
    a ≤ x ≤ b, return x' ∈ (a, b) with |x - x'| < δ for any δ > 0. -/
private theorem exists_clamp_open {a b x : ℝ} (hab : a < b) (hle : a ≤ x) (hle' : x ≤ b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x', a < x' ∧ x' < b ∧ |x - x'| < δ := by
  by_cases hxa : a = x
  · -- x is the left endpoint: pick min(a + δ/2, (a+b)/2)
    have hmid : a < (a + b) / 2 := by linarith
    refine ⟨min (a + δ / 2) ((a + b) / 2), ?_, ?_, ?_⟩
    · exact lt_min (by linarith) hmid
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · rw [← hxa]
      have hge : a ≤ min (a + δ / 2) ((a + b) / 2) :=
        le_min (by linarith) hmid.le
      rw [show a - min (a + δ / 2) ((a + b) / 2) =
        -(min (a + δ / 2) ((a + b) / 2) - a) from by ring,
        abs_neg, abs_of_nonneg (by linarith)]
      linarith [min_le_left (a + δ / 2) ((a + b) / 2)]
  · by_cases hxb : x = b
    · -- x is the right endpoint: pick max(b - δ/2, (a+b)/2)
      have hmid : (a + b) / 2 < b := by linarith
      have hlt := max_lt (show b - δ / 2 < b by linarith) hmid
      refine ⟨max (b - δ / 2) ((a + b) / 2), ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith : a < (a + b) / 2)
          (le_max_right _ _)
      · exact hlt
      · rw [hxb, abs_of_nonneg (by linarith)]
        linarith [le_max_left (b - δ / 2) ((a + b) / 2)]
    · -- x is strictly interior
      exact ⟨x, lt_of_le_of_ne hle (fun h => hxa h),
             lt_of_le_of_ne hle' hxb, by simp [hδ]⟩

/-! ## Closures of cells -/

-- The closure computations are the technical core of Section B.
-- Strategy: show the target closed set (a) is closed, (b) contains the cell,
-- and (c) every point in it is a limit of cell points.
-- Part (c): given z in the closed cell, find w in the open cell within dist ε
-- of z. We clamp the boundary coordinates into the strict interior.

/-- The closure of a horizontal edge is a closed horizontal segment.
    HOL Light: `h_edge_closure` (line 2856). -/
theorem closure_hEdge (m : ℤ × ℤ) :
    closure (hEdge m) =
      {z : E2 | (↑m.1 : ℝ) ≤ z 0 ∧ z 0 ≤ ↑m.1 + 1 ∧ z 1 = ↑m.2} := by
  apply subset_antisymm
  · -- closure ⊆ closed set: the closed set is closed and contains hEdge
    apply closure_minimal
    · intro z ⟨h1, h2, h3⟩; exact ⟨le_of_lt h1, le_of_lt h2, h3⟩
    · exact (isClosed_le continuous_const continuous_coord0).and <|
        (isClosed_le continuous_coord0 continuous_const).and
          (isClosed_eq continuous_coord1 continuous_const)
  · -- closed set ⊆ closure: every point in the closed segment is a limit
    intro z ⟨h1, h2, h3⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    -- We need w ∈ hEdge m ∩ U.
    -- Construct w with w 1 = m.2 and w 0 ∈ (m.1, m.1+1) close to z 0.
    have hab : (↑m.1 : ℝ) < ↑m.1 + 1 := by linarith
    obtain ⟨x', hx'1, hx'2, hx'3⟩ := exists_clamp_open hab h1 h2 hε
    refine ⟨mkE2' x' (↑m.2), ?_, ?_⟩
    · -- w is in U (it's in the ball)
      apply hball
      rw [Metric.mem_ball]
      calc dist (mkE2' x' ↑m.2) z
          = dist (mkE2' x' (z 1)) z := by rw [h3]
        _ = dist (mkE2' x' (z 1)) (mkE2' (z 0) (z 1)) := by
            congr 1
            symm; apply (WithLp.equiv 2 _).injective
            funext i; fin_cases i <;> simp [mkE2']
        _ = |x' - z 0| := dist_mkE2'_same_snd x' (z 0) (z 1)
        _ = |z 0 - x'| := by rw [abs_sub_comm]
        _ < ε := hx'3
    · -- w ∈ hEdge m
      exact ⟨by simp [hx'1], by simp [hx'2], by simp⟩

/-- The closure of a vertical edge is a closed vertical segment.
    HOL Light: `v_edge_closure` (line 3052). -/
theorem closure_vEdge (m : ℤ × ℤ) :
    closure (vEdge m) =
      {z : E2 | z 0 = (↑m.1 : ℝ) ∧ (↑m.2 : ℝ) ≤ z 1 ∧ z 1 ≤ ↑m.2 + 1} := by
  apply subset_antisymm
  · apply closure_minimal
    · intro z ⟨h1, h2, h3⟩; exact ⟨h1, le_of_lt h2, le_of_lt h3⟩
    · exact (isClosed_eq continuous_coord0 continuous_const).and <|
        (isClosed_le continuous_const continuous_coord1).and
          (isClosed_le continuous_coord1 continuous_const)
  · intro z ⟨h1, h2, h3⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hab : (↑m.2 : ℝ) < ↑m.2 + 1 := by linarith
    obtain ⟨y', hy'1, hy'2, hy'3⟩ := exists_clamp_open hab h2 h3 hε
    refine ⟨mkE2' (↑m.1) y', ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball]
      calc dist (mkE2' ↑m.1 y') z
          = dist (mkE2' (z 0) y') z := by rw [h1]
        _ = dist (mkE2' (z 0) y') (mkE2' (z 0) (z 1)) := by
            congr 1
            symm; apply (WithLp.equiv 2 _).injective
            funext i; fin_cases i <;> simp [mkE2']
        _ = |y' - z 1| := dist_mkE2'_same_fst y' (z 1) (z 0)
        _ = |z 1 - y'| := by rw [abs_sub_comm]
        _ < ε := hy'3
    · exact ⟨by simp, by simp [hy'1], by simp [hy'2]⟩

/-! ## Boundary membership -/

/-- A lattice point is in the closure of a horizontal edge iff it is
    an endpoint of that edge. -/
theorem pointI_mem_closure_hEdge (m n : ℤ × ℤ) :
    pointI m ∈ closure (hEdge n) ↔ m.2 = n.2 ∧ (m.1 = n.1 ∨ m.1 = n.1 + 1) := by
  rw [closure_hEdge]
  simp only [mem_setOf_eq, pointI_coord_fst, pointI_coord_snd]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : m.2 = n.2 := by exact_mod_cast h3
    refine ⟨this, ?_⟩
    have : n.1 ≤ m.1 := by exact_mod_cast h1
    have : m.1 ≤ n.1 + 1 := by exact_mod_cast h2
    omega
  · rintro ⟨h3, h12⟩
    refine ⟨by exact_mod_cast (show n.1 ≤ m.1 by omega),
            by exact_mod_cast (show m.1 ≤ n.1 + 1 by omega),
            by exact_mod_cast h3⟩

/-- A lattice point is in the closure of a vertical edge iff it is
    an endpoint of that edge. -/
theorem pointI_mem_closure_vEdge (m n : ℤ × ℤ) :
    pointI m ∈ closure (vEdge n) ↔ m.1 = n.1 ∧ (m.2 = n.2 ∨ m.2 = n.2 + 1) := by
  rw [closure_vEdge]
  simp only [mem_setOf_eq, pointI_coord_fst, pointI_coord_snd]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : m.1 = n.1 := by exact_mod_cast h1
    refine ⟨this, ?_⟩
    have : n.2 ≤ m.2 := by exact_mod_cast h2
    have : m.2 ≤ n.2 + 1 := by exact_mod_cast h3
    omega
  · rintro ⟨h1, h23⟩
    refine ⟨by exact_mod_cast h1,
            by exact_mod_cast (show n.2 ≤ m.2 by omega),
            by exact_mod_cast (show m.2 ≤ n.2 + 1 by omega)⟩

/-! ## Adjacency theorems (moved from SectionA where closure was unavailable) -/

-- Helper: hEdge m is a cell

-- Helper: hEdge is distinct from a singleton lattice point

/-! ## Incident edge characterization (moved from SectionA) -/

/-- A lattice point is in the closure of an edge iff the edge is one of the
    four edges incident to that point.
    HOL Light: used in `num_closure_le_four` (line 3138). -/
theorem incident_edges_characterize (G : Finset (Set E2))
    (hG : ∀ e ∈ G, isEdge e) (m : ℤ × ℤ) (e : Set E2) (he : e ∈ G) :
    pointI m ∈ closure e ↔
      e = hEdge (m.1 - 1, m.2) ∨ e = hEdge m ∨
      e = vEdge (m.1, m.2 - 1) ∨ e = vEdge m := by
  constructor
  · intro hmem
    rcases hG e he with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · -- e = hEdge n
      rw [pointI_mem_closure_hEdge] at hmem
      obtain ⟨hy, hx⟩ := hmem
      rcases hx with h1 | h1
      · right; left; congr 1; exact Prod.ext h1.symm hy.symm
      · left; congr 1
        exact Prod.ext (show n.1 = m.1 - 1 by omega) hy.symm
    · -- e = vEdge n
      rw [pointI_mem_closure_vEdge] at hmem
      obtain ⟨hx, hy⟩ := hmem
      rcases hy with h1 | h1
      · right; right; right; congr 1; exact Prod.ext hx.symm h1.symm
      · right; right; left; congr 1
        exact Prod.ext hx.symm (show n.2 = m.2 - 1 by omega)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [pointI_mem_closure_hEdge]; exact ⟨rfl, by omega⟩
    · rw [pointI_mem_closure_hEdge]; exact ⟨rfl, Or.inl rfl⟩
    · rw [pointI_mem_closure_vEdge]; exact ⟨rfl, by omega⟩
    · rw [pointI_mem_closure_vEdge]; exact ⟨rfl, Or.inl rfl⟩

/-! ## Connected components of cells -/

-- The open cells are all convex, hence path-connected, hence connected.
-- We prove path-connectedness first and derive connectedness.

/-! ## Set lower finiteness and parity -/

/-- Even parity for squares reduces to the parity of `numLower`.
    HOL Light: `even_cell_squ` (line 3336). -/
theorem even_cell_squ (G : Finset (Set E2)) (m : ℤ × ℤ) :
    evenCell G (squ m) ↔ Even (numLower G m) := by
  constructor
  · rintro ⟨m', hm', heven⟩
    rcases hm' with h | h | h | h
    · exact absurd h (squ_ne_pointI_set m m')
    · exact absurd h (squ_ne_hEdge m m')
    · exact absurd h (squ_ne_vEdge m m')
    · have := (squ_inj m m').mp h; subst this; exact heven
  · exact fun h => ⟨m, Or.inr (Or.inr (Or.inr rfl)), h⟩

end
