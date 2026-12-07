/-
Copyright (c) 2025 LARA, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LARA, EPFL
-/
import JordanCurveTheorem.SectionE_Parity

/-!
# Section F: Integer Arithmetic, Closed Squares, Component Filling, and Reflections
## HOL Light: Section F (Lines 9413–12021)

This section covers:
- Integer absolute value (`num_abs_of_int`) — handled by `Int.natAbs` in Mathlib
- Grid navigation inverses (`right_left`)
- Closed unit squares (`squc`) and proof that `closure (squ p) = squc p`
- Edge adjacency of squares (`adj_edge`)
- Connected component filling: every component of `ctop G` contains a square,
  and every square in a component has a nearby edge of G
- Along-segment analysis (`along_seg`)
- Reflections (`reflAf`, `reflBf`, `reflCf`) and their homeomorphism properties
- `IMAGE2` (lifting a map to act on sets of sets)
- General homeomorphism lemmas (bijection, closedness preservation)

Key downstream definitions: `squc`, `adj_edge`, `along_seg`, `reflAf`, `reflBf`,
`reflCf`, `reflAi`, `reflBi`, `reflCi`, `IMAGE2`.
-/

open Set Topology

noncomputable section

/-! ## Grid navigation inverses -/

/-- `right` and `left` are inverses, `up` and `down` are inverses,
    and `up`/`right` commute.
    HOL Light: `right_left` (line 9535). -/
@[simp] theorem right_left (m : ℤ × ℤ) : right (left m) = m := by
  simp [right, left]
@[simp] theorem left_right (m : ℤ × ℤ) : left (right m) = m := by
  simp [right, left]
@[simp] theorem up_down (m : ℤ × ℤ) : up (down m) = m := by
  simp [up, down]
@[simp] theorem down_up (m : ℤ × ℤ) : down (up m) = m := by
  simp [up, down]

/-! ## Closed unit square -/

/-- The closed unit square with bottom-left corner at `pointI m`.
    HOL Light: `squc p` (line 9548). -/
def squc (m : ℤ × ℤ) : Set E2 :=
  {z | (↑m.1 : ℝ) ≤ z 0 ∧ z 0 ≤ ↑m.1 + 1 ∧
       (↑m.2 : ℝ) ≤ z 1 ∧ z 1 ≤ ↑m.2 + 1}

/-- The closed square is closed.
    HOL Light: `squc_closed` (line 9602). -/
theorem squc_isClosed (m : ℤ × ℤ) : IsClosed (squc m) := by
  simp only [squc, setOf_and]
  apply IsClosed.inter _ (IsClosed.inter _ (IsClosed.inter _ _))
  all_goals (first
    | exact isClosed_le continuous_const (by fun_prop)
    | exact isClosed_le (by fun_prop) continuous_const)

/-- The open square is contained in the closed square.
    HOL Light: `squ_subset_sqc` (line 9613). -/
theorem squ_subset_squc (m : ℤ × ℤ) : squ m ⊆ squc m := by
  intro z hz
  simp only [squ, mem_setOf_eq] at hz
  simp only [squc, mem_setOf_eq]
  exact ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2.1, le_of_lt hz.2.2.2⟩

set_option maxHeartbeats 400000 in
-- Elevated heartbeats: the closure witness uses a convex combination whose membership in
-- `squ` requires `simp`/`nlinarith` on four coordinate inequalities simultaneously.
/-- The closure of an open unit square is the closed unit
    square. Uses convex-combination witness with center.
    HOL Light: `squ_closure` (line 10186). -/
theorem squ_closure (m : ℤ × ℤ) :
    closure (squ m) = squc m := by
  apply Subset.antisymm
  · exact closure_minimal (squ_subset_squc m)
      (squc_isClosed m)
  · intro z hz
    simp only [squc, mem_setOf_eq] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    set c : E2 := (WithLp.equiv 2 _).symm
      ![↑m.1 + (1 : ℝ) / 2, ↑m.2 + (1 : ℝ) / 2]
    set t := min (ε / 2) (1 / 2 : ℝ)
    have ht : 0 < t := by positivity
    have hth : t ≤ 1 / 2 := min_le_right _ _
    have hte : t ≤ ε / 2 := min_le_left _ _
    have h1t : (0 : ℝ) ≤ 1 - t := by linarith
    set w := (1 - t) • z + t • c
    refine ⟨w, ?_, ?_⟩
    · simp only [squ, mem_setOf_eq, w, c, gt_iff_lt]
      simp only [one_div, WithLp.equiv_symm_apply,
        Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hx0 := mul_nonneg h1t
        (show (0 : ℝ) ≤ z.ofLp 0 - ↑m.1 by linarith)
      have hx1 := mul_nonneg h1t
        (show (0 : ℝ) ≤ ↑m.1 + 1 - z.ofLp 0
          by linarith)
      have hy0 := mul_nonneg h1t
        (show (0 : ℝ) ≤ z.ofLp 1 - ↑m.2 by linarith)
      have hy1 := mul_nonneg h1t
        (show (0 : ℝ) ≤ ↑m.2 + 1 - z.ofLp 1
          by linarith)
      exact ⟨by nlinarith, by nlinarith,
        by nlinarith, by nlinarith⟩
    · rw [dist_comm, dist_eq_norm]
      have key : w - z = t • (c - z) := by
        ext i; simp [w, smul_eq_mul]; ring
      rw [key, norm_smul, Real.norm_of_nonneg ht.le]
      have hdc : dist c z < 1 := by
        rw [EuclideanSpace.dist_eq]
        have hlt : ∑ i : Fin 2,
            dist (c.ofLp i) (z.ofLp i) ^ 2 < 1 := by
          simp only [Fin.sum_univ_two, c,
            WithLp.equiv_symm_apply, Fin.isValue,
            Matrix.cons_val_zero,
            Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Real.dist_eq]
          have := (abs_sub_le_iff.mpr
            ⟨by linarith, by linarith⟩ :
            |↑m.1 + 1 / 2 - z.ofLp 0| ≤ 1 / 2)
          have := (abs_sub_le_iff.mpr
            ⟨by linarith, by linarith⟩ :
            |↑m.2 + 1 / 2 - z.ofLp 1| ≤ 1 / 2)
          nlinarith [sq_abs (↑m.1 + 1 / 2 - z.ofLp 0),
            sq_abs (↑m.2 + 1 / 2 - z.ofLp 1)]
        calc Real.sqrt _ < Real.sqrt 1 :=
              Real.sqrt_lt_sqrt
                (Finset.sum_nonneg fun i _ =>
                  by positivity)
                hlt
          _ = 1 := by simp
      calc t * ‖c - z‖
          = t * dist c z := by rw [dist_eq_norm]
        _ < t * 1 := mul_lt_mul_of_pos_left hdc ht
        _ ≤ ε / 2 := by linarith
        _ < ε := by linarith

/-- A horizontal edge is in the closure of the square below.
    HOL Light: `squ_closure_h` (line 9936). -/
theorem squ_closure_h (m : ℤ × ℤ) :
    hEdge m ⊆ closure (squ m) := by
  rw [squ_closure]; intro z hz
  simp only [hEdge, squc, mem_setOf_eq] at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1],
    by linarith [hz.2.2], by linarith [hz.2.2]⟩

/-- A horizontal edge is in the closure of the square
    above.
    HOL Light: `squ_closure_up_h` (line 9981). -/
theorem squ_closure_up_h (m : ℤ × ℤ) :
    hEdge (up m) ⊆ closure (squ m) := by
  rw [squ_closure]; intro z hz
  simp only [hEdge, up, squc, mem_setOf_eq] at hz ⊢
  push_cast at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1],
    by linarith [hz.2.2], by linarith [hz.2.2]⟩

/-- HOL Light: `squ_closure_down_h` (line 10026). -/
theorem squ_closure_down_h (m : ℤ × ℤ) :
    hEdge m ⊆ closure (squ (down m)) := by
  rw [squ_closure]; intro z hz
  simp only [hEdge, down, squc, mem_setOf_eq] at hz ⊢
  push_cast at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1],
    by linarith [hz.2.2], by linarith [hz.2.2]⟩

/-- A vertical edge is in the closure of the square to the
    right.
    HOL Light: `squ_closure_v` (line 10040). -/
theorem squ_closure_v (m : ℤ × ℤ) :
    vEdge m ⊆ closure (squ m) := by
  rw [squ_closure]; intro z hz
  simp only [vEdge, squc, mem_setOf_eq] at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.1],
    by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- HOL Light: `squ_closure_right_v` (line 10085). -/
theorem squ_closure_right_v (m : ℤ × ℤ) :
    vEdge (right m) ⊆ closure (squ m) := by
  rw [squ_closure]; intro z hz
  simp only [vEdge, right, squc, mem_setOf_eq] at hz ⊢
  push_cast at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.1],
    by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- HOL Light: `squ_closure_left_v` (line 10134). -/
theorem squ_closure_left_v (m : ℤ × ℤ) :
    vEdge m ⊆ closure (squ (left m)) := by
  rw [squ_closure]; intro z hz
  simp only [vEdge, left, squc, mem_setOf_eq] at hz ⊢
  push_cast at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.1],
    by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-! ## Component containment lemmas -/

/-- A cell not in curveCells lies in the complement. -/
private theorem cell_subset_complementCurve' (G : Segment)
    {C : Set E2} (hC : isCell C)
    (hnot : C ∉ curveCells G.edges) :
    C ⊆ complementCurve G.edges := by
  intro z hz
  simp only [complementCurve, mem_compl_iff, mem_sUnion]
  push Not; intro S hS hzS
  obtain ⟨ctS, rfl⟩ :=
    curveCells_subset_cell G.edges G.all_edges S hS
  obtain ⟨ctC, rfl⟩ := hC
  obtain ⟨_, _, huniq⟩ := cell_partition z
  have := (huniq ctC hz).trans (huniq ctS hzS).symm
  subst this; exact hnot hS

/-- Squares lie in the complement of the curve. -/
private theorem squ_subset_complementCurve (G : Segment)
    (m : ℤ × ℤ) : squ m ⊆ complementCurve G.edges :=
  cell_subset_complementCurve' G ⟨.squ m, rfl⟩
    (curveCells_not_squ G m)

/-- If an edge in G touches a lattice point, the point
    is in the union of curve cells. -/
private theorem edge_in_G_pointI_in_curveCells
    (G : Segment) {e : Set E2} (heG : e ∈ G.edges)
    {m : ℤ × ℤ} (hcl : pointI m ∈ closure e) :
    pointI m ∈ ⋃₀ (curveCells G.edges : Set (Set E2)) :=
  Set.mem_sUnion.mpr ⟨{pointI m},
    Set.mem_union_right _
      ⟨m, rfl, closure_mono
        (Set.subset_sUnion_of_mem
          (Finset.mem_coe.mpr heG)) hcl⟩, rfl⟩

/-- If a horizontal edge is in a component, then a surrounding rectangle
    is in the component.
    HOL Light: `comp_h_rect` (line 10331). -/
theorem comp_hEdge_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : hEdge m ⊆
      connectedComponentIn (complementCurve G.edges) x) :
    rectangle (m.1, m.2 - 1) (m.1 + 1, m.2 + 1) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzE⟩ := hEdge_nonempty m
  have h1 : z ∈ rectangle (m.1, m.2 - 1)
      (m.1 + 1, m.2 + 1) := by
    rw [rectangle_h_decomp m]
    exact Or.inl (Or.inr hzE)
  have h2 : rectangle (m.1, m.2 - 1) (m.1 + 1, m.2 + 1)
      ⊆ complementCurve G.edges := by
    rw [rectangle_h_decomp m]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G (down m))
        (fun w hw =>
          connectedComponentIn_subset _ _ (h hw)))
      (squ_subset_complementCurve G m)
  have hpc := (rectangle_convex (m.1, m.2 - 1)
    (m.1 + 1, m.2 + 1)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (h hzE)).ge

/-- If a vertical edge is in a component, then a surrounding rectangle
    is in the component.
    HOL Light: `comp_v_rect` (line 10376). -/
theorem comp_vEdge_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : vEdge m ⊆
      connectedComponentIn (complementCurve G.edges) x) :
    rectangle (m.1 - 1, m.2) (m.1 + 1, m.2 + 1) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzE⟩ := vEdge_nonempty m
  have h1 : z ∈ rectangle (m.1 - 1, m.2)
      (m.1 + 1, m.2 + 1) := by
    rw [rectangle_v_decomp m]
    exact Or.inl (Or.inr hzE)
  have h2 : rectangle (m.1 - 1, m.2) (m.1 + 1, m.2 + 1)
      ⊆ complementCurve G.edges := by
    rw [rectangle_v_decomp m]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G (left m))
        (fun w hw =>
          connectedComponentIn_subset _ _ (h hw)))
      (squ_subset_complementCurve G m)
  have hpc := (rectangle_convex (m.1 - 1, m.2)
    (m.1 + 1, m.2 + 1)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (h hzE)).ge

set_option maxHeartbeats 200000 in
-- Elevated heartbeats: convexity requires `nlinarith` to close four coordinate inequalities
-- involving products of `a`, `1 - a`, and differences of `PiLp` components.
/-- `longV m` is convex.
    HOL Light: `long_v_convex` (line 10421). -/
theorem longV_convex (m : ℤ × ℤ) : Convex ℝ (longV m) := by
  intro x hx y hy a b ha hb hab
  simp only [longV, mem_setOf_eq] at hx hy ⊢
  simp only [smul_eq_mul, PiLp.add_apply,
    PiLp.smul_apply]
  have hb1 : b = 1 - a := by linarith
  subst hb1
  refine ⟨?_, ?_, ?_⟩
  · rw [hx.1, hy.1]; ring
  · nlinarith [
      mul_nonneg ha (le_of_lt (show (0 : ℝ) <
        x.ofLp 1 - (↑m.2 - 1) by linarith [hx.2.1])),
      mul_nonneg (show (0:ℝ) ≤ 1 - a by linarith)
        (le_of_lt (show (0:ℝ) <
          y.ofLp 1 - (↑m.2 - 1)
          by linarith [hy.2.1])),
      show a * (x.ofLp 1 - (↑m.2 - 1)) +
        (1 - a) * (y.ofLp 1 - (↑m.2 - 1)) =
        a * x.ofLp 1 + (1 - a) * y.ofLp 1 -
          (↑m.2 - 1) from by ring]
  · nlinarith [
      mul_nonneg ha (le_of_lt (show (0 : ℝ) <
        (↑m.2 + 1) - x.ofLp 1
        by linarith [hx.2.2])),
      mul_nonneg (show (0:ℝ) ≤ 1 - a by linarith)
        (le_of_lt (show (0:ℝ) <
          (↑m.2 + 1) - y.ofLp 1
          by linarith [hy.2.2])),
      show a * ((↑m.2 + 1) - x.ofLp 1) +
        (1 - a) * ((↑m.2 + 1) - y.ofLp 1) =
        (↑m.2 + 1) - (a * x.ofLp 1 +
          (1 - a) * y.ofLp 1) from by ring]

/-- If pointI m is in a component, then longV m is in the component.
    HOL Light: `comp_pointI_long` (line 10442). -/
theorem comp_pointI_longV (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : pointI m ∈
      connectedComponentIn (complementCurve G.edges) x) :
    longV m ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  have hcomp := connectedComponentIn_subset _ _ h
  have h1 : pointI m ∈ longV m := by
    simp only [longV, mem_setOf_eq,
      pointI_coord_fst, pointI_coord_snd]
    exact ⟨by norm_cast, by linarith,
      by linarith⟩
  have h2 : longV m ⊆ complementCurve G.edges := by
    rw [longV_union]
    refine Set.union_subset
      (Set.union_subset ?_ ?_) ?_
    · have : vEdge (down m) ∉ G.edges := by
        intro hvG; exact hcomp
          (edge_in_G_pointI_in_curveCells G hvG
            ((pointI_mem_closure_vEdge m (down m)).mpr
              ⟨by simp [down],
               Or.inr (by simp [down])⟩))
      exact cell_subset_complementCurve' G
        ⟨.vEdge (down m), rfl⟩
        (mt (curveCells_vEdge G (down m)).mp this)
    · intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact hcomp
    · have : vEdge m ∉ G.edges := by
        intro hvG; exact hcomp
          (edge_in_G_pointI_in_curveCells G hvG
            ((pointI_mem_closure_vEdge m m).mpr
              ⟨rfl, Or.inl rfl⟩))
      exact cell_subset_complementCurve' G
        ⟨.vEdge m, rfl⟩
        (mt (curveCells_vEdge G m).mp this)
  exact ((longV_convex m).isPreconnected.subset_connectedComponentIn
    h1 h2).trans (connectedComponentIn_eq h).ge

/-- If h_edge m is in the component, then squ m is in the component.
    HOL Light: `comp_h_squ` (line 10498). -/
theorem comp_hEdge_squ (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : hEdge m ⊆
      connectedComponentIn (complementCurve G.edges) x) :
    squ m ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  have hrect := comp_hEdge_rect G m x h
  rw [rectangle_h_decomp m] at hrect
  exact Set.subset_union_right.trans hrect

/-- If v_edge m is in the component, then squ m is in the component.
    HOL Light: `comp_v_squ` (line 10517). -/
theorem comp_vEdge_squ (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : vEdge m ⊆
      connectedComponentIn (complementCurve G.edges) x) :
    squ m ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  have hrect := comp_vEdge_rect G m x h
  rw [rectangle_v_decomp m] at hrect
  exact Set.subset_union_right.trans hrect

/-- If pointI m is in the component, then squ m is in the component.
    HOL Light: `comp_p_squ` (line 10536). -/
theorem comp_pointI_squ (G : Segment) (m : ℤ × ℤ) (x : E2)
    (h : pointI m ∈
      connectedComponentIn (complementCurve G.edges) x) :
    squ m ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  have hlV := comp_pointI_longV G m x h
  rw [longV_union] at hlV
  exact comp_vEdge_squ G m x
    (Set.subset_union_right.trans hlV)

/-- A nonempty component of ctop G contains some square.
    HOL Light: `comp_squ` (line 10553). -/
theorem comp_contains_squ (G : Segment) (x : E2)
    (hne : (connectedComponentIn
      (complementCurve G.edges) x).Nonempty) :
    ∃ m, squ m ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  -- Use unions_cellOf_component: component = ⋃₀ cellOf'(component)
  rw [← unions_cellOf_component G x] at hne
  obtain ⟨z, hz⟩ := hne
  rw [Set.mem_sUnion] at hz
  obtain ⟨C, ⟨⟨ct, rfl⟩, hCK⟩, hzC⟩ := hz
  match ct with
  | .point m => exact ⟨m, comp_pointI_squ G m x
      (hCK (Set.mem_singleton_iff.mpr rfl))⟩
  | .hEdge m => exact ⟨m, comp_hEdge_squ G m x hCK⟩
  | .vEdge m => exact ⟨m, comp_vEdge_squ G m x hCK⟩
  | .squ m => exact ⟨m, hCK⟩

/-! ## Rectangle extension lemmas (used for flood fill) -/

/-- If squ m is in the component and v_edge m is not in G,
    then the left rectangle is in the component.
    HOL Light: `comp_squ_left_rect_v` (line 10584). -/
theorem comp_squ_left_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hv : vEdge m ∉ G.edges) :
    rectangle (m.1 - 1, m.2) (m.1 + 1, m.2 + 1) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzS⟩ := squ_nonempty m
  have h1 : z ∈ rectangle (m.1 - 1, m.2)
      (m.1 + 1, m.2 + 1) := by
    rw [rectangle_v_decomp m]; exact Or.inr hzS
  have h2 : rectangle (m.1 - 1, m.2) (m.1 + 1, m.2 + 1)
      ⊆ complementCurve G.edges := by
    rw [rectangle_v_decomp m]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G (left m))
        (cell_subset_complementCurve' G
          ⟨.vEdge m, rfl⟩
          (mt (curveCells_vEdge G m).mp hv)))
      (squ_subset_complementCurve G m)
  have hpc := (rectangle_convex (m.1 - 1, m.2)
    (m.1 + 1, m.2 + 1)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (hsqu hzS)).ge

/-- HOL Light: `comp_squ_right_rect` (line 10712). -/
theorem comp_squ_right_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hv : vEdge (right m) ∉ G.edges) :
    rectangle (m.1, m.2) (m.1 + 2, m.2 + 1) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzS⟩ := squ_nonempty m
  have hrect : rectangle (m.1, m.2) (m.1 + 2, m.2 + 1) =
      squ m ∪ vEdge (right m) ∪ squ (right m) := by
    have := rectangle_v_decomp (right m)
    rw [left_right] at this
    convert this using 2 <;> ext <;> simp [right] ; omega
  have h1 : z ∈ rectangle (m.1, m.2) (m.1 + 2, m.2 + 1) := by
    rw [hrect]; exact Or.inl (Or.inl hzS)
  have h2 : rectangle (m.1, m.2) (m.1 + 2, m.2 + 1) ⊆
      complementCurve G.edges := by
    rw [hrect]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G m)
        (cell_subset_complementCurve' G
          ⟨.vEdge (right m), rfl⟩
          (mt (curveCells_vEdge G (right m)).mp hv)))
      (squ_subset_complementCurve G (right m))
  have hpc := (rectangle_convex (m.1, m.2)
    (m.1 + 2, m.2 + 1)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (hsqu hzS)).ge

/-- HOL Light: `comp_squ_down_rect` (line 10784). -/
theorem comp_squ_down_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hh : hEdge m ∉ G.edges) :
    rectangle (m.1, m.2 - 1) (m.1 + 1, m.2 + 1) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzS⟩ := squ_nonempty m
  have h1 : z ∈ rectangle (m.1, m.2 - 1)
      (m.1 + 1, m.2 + 1) := by
    rw [rectangle_h_decomp m]; exact Or.inr hzS
  have h2 : rectangle (m.1, m.2 - 1) (m.1 + 1, m.2 + 1)
      ⊆ complementCurve G.edges := by
    rw [rectangle_h_decomp m]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G (down m))
        (cell_subset_complementCurve' G
          ⟨.hEdge m, rfl⟩
          (mt (curveCells_hEdge G m).mp hh)))
      (squ_subset_complementCurve G m)
  have hpc := (rectangle_convex (m.1, m.2 - 1)
    (m.1 + 1, m.2 + 1)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (hsqu hzS)).ge

/-- HOL Light: `comp_squ_up_rect` (line 10862). -/
theorem comp_squ_up_rect (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hh : hEdge (up m) ∉ G.edges) :
    rectangle (m.1, m.2) (m.1 + 1, m.2 + 2) ⊆
      connectedComponentIn (complementCurve G.edges) x := by
  obtain ⟨z, hzS⟩ := squ_nonempty m
  have hrect : rectangle (m.1, m.2) (m.1 + 1, m.2 + 2) =
      squ m ∪ hEdge (up m) ∪ squ (up m) := by
    have := rectangle_h_decomp (up m)
    rw [down_up] at this
    convert this using 2 <;> ext <;> simp [up] ; omega
  have h1 : z ∈ rectangle (m.1, m.2) (m.1 + 1, m.2 + 2) := by
    rw [hrect]; exact Or.inl (Or.inl hzS)
  have h2 : rectangle (m.1, m.2) (m.1 + 1, m.2 + 2) ⊆
      complementCurve G.edges := by
    rw [hrect]
    exact Set.union_subset
      (Set.union_subset
        (squ_subset_complementCurve G m)
        (cell_subset_complementCurve' G
          ⟨.hEdge (up m), rfl⟩
          (mt (curveCells_hEdge G (up m)).mp hh)))
      (squ_subset_complementCurve G (up m))
  have hpc := (rectangle_convex (m.1, m.2)
    (m.1 + 1, m.2 + 2)).isPreconnected
  exact (hpc.subset_connectedComponentIn h1 h2).trans
    (connectedComponentIn_eq (hsqu hzS)).ge

/-- If squ m is in the component and no edge of G borders it,
    then all 4 neighboring squares are in the component.
    HOL Light: `comp_squ_right_left` (line 10883). -/
theorem comp_squ_neighbors (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hno : ∀ e ∈ G.edges, ¬(e ⊆ closure (squ m))) :
    squ (left m) ⊆ connectedComponentIn (complementCurve G.edges) x ∧
    squ (right m) ⊆ connectedComponentIn (complementCurve G.edges) x ∧
    squ (down m) ⊆ connectedComponentIn (complementCurve G.edges) x ∧
    squ (up m) ⊆ connectedComponentIn (complementCurve G.edges) x := by
  have hvl : vEdge m ∉ G.edges :=
    fun h => hno _ h (squ_closure_v m)
  have hvr : vEdge (right m) ∉ G.edges :=
    fun h => hno _ h (squ_closure_right_v m)
  have hhd : hEdge m ∉ G.edges :=
    fun h => hno _ h (squ_closure_h m)
  have hhu : hEdge (up m) ∉ G.edges :=
    fun h => hno _ h (squ_closure_up_h m)
  have hl := comp_squ_left_rect G m x hsqu hvl
  have hr := comp_squ_right_rect G m x hsqu hvr
  have hd := comp_squ_down_rect G m x hsqu hhd
  have hu := comp_squ_up_rect G m x hsqu hhu
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- left: squ(left m) ⊆ rectangle_v m ⊆ component
    rw [rectangle_v_decomp m] at hl
    exact (Set.subset_union_left.trans
      Set.subset_union_left).trans hl
  · -- right: squ(right m) ⊆ rect (m.1,m.2)(m.1+2,m.2+1)
    have hrect : rectangle (m.1, m.2) (m.1 + 2, m.2 + 1) =
        squ m ∪ vEdge (right m) ∪ squ (right m) := by
      have := rectangle_v_decomp (right m)
      rw [left_right] at this
      convert this using 2 <;> ext <;> simp [right] ; omega
    rw [hrect] at hr
    exact Set.subset_union_right.trans hr
  · -- down: squ(down m) ⊆ rectangle_h m ⊆ component
    rw [rectangle_h_decomp m] at hd
    exact (Set.subset_union_left.trans
      Set.subset_union_left).trans hd
  · -- up: squ(up m) ⊆ rect (m.1,m.2)(m.1+1,m.2+2)
    have hrect : rectangle (m.1, m.2) (m.1 + 1, m.2 + 2) =
        squ m ∪ hEdge (up m) ∪ squ (up m) := by
      have := rectangle_h_decomp (up m)
      rw [down_up] at this
      convert this using 2 <;> ext <;> simp [up] ; omega
    rw [hrect] at hu
    exact Set.subset_union_right.trans hu

/-- Grid induction: reducing L1 distance by moving to a neighbor.
    HOL Light: `squ_induct` (line 10930). -/
theorem squ_induct (G : Segment) (m n : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hno : ∀ k, squ k ⊆ connectedComponentIn (complementCurve G.edges) x →
           ∀ e ∈ G.edges, ¬(e ⊆ closure (squ k))) :
    squ n ⊆ connectedComponentIn (complementCurve G.edges) x := by
  suffices ∀ d n, d = (n.1 - m.1).natAbs +
      (n.2 - m.2).natAbs →
      squ n ⊆ connectedComponentIn
        (complementCurve G.edges) x by
    exact this _ n rfl
  intro d; induction d with
  | zero =>
    intro n hn
    have : n = m := Prod.ext (by omega) (by omega)
    subst this; exact hsqu
  | succ d ih =>
    intro n hn
    -- Find neighbor p of n closer to m
    by_cases hfst : n.1 = m.1
    · -- x-coords equal → move vertically
      by_cases hlt : n.2 < m.2
      · -- n below m: go up. p = up n, then n = down p
        have hp : d = ((up n).1 - m.1).natAbs +
            ((up n).2 - m.2).natAbs := by
          simp only [up]; omega
        have := comp_squ_neighbors G (up n) x
          (ih (up n) hp) (hno (up n) (ih (up n) hp))
        rw [down_up] at this; exact this.2.2.1
      · -- n above m: go down. p = down n
        have hne : n.2 ≠ m.2 := by omega
        have hgt : n.2 > m.2 := by omega
        have hp : d = ((down n).1 - m.1).natAbs +
            ((down n).2 - m.2).natAbs := by
          simp only [down]; omega
        have := comp_squ_neighbors G (down n) x
          (ih (down n) hp) (hno (down n) (ih (down n) hp))
        rw [up_down] at this; exact this.2.2.2
    · -- x-coords differ → move horizontally
      by_cases hlt : n.1 < m.1
      · -- n left of m: go right. p = right n
        have hp : d = ((right n).1 - m.1).natAbs +
            ((right n).2 - m.2).natAbs := by
          simp only [right]; omega
        have := comp_squ_neighbors G (right n) x
          (ih (right n) hp)
          (hno (right n) (ih (right n) hp))
        rw [left_right] at this; exact this.1
      · -- n right of m: go left. p = left n
        have hgt : n.1 > m.1 := by omega
        have hp : d = ((left n).1 - m.1).natAbs +
            ((left n).2 - m.2).natAbs := by
          simp only [left]; omega
        have := comp_squ_neighbors G (left n) x
          (ih (left n) hp)
          (hno (left n) (ih (left n) hp))
        rw [right_left] at this; exact this.2.1

/-- If no edge of G touches any square in the component,
    then every square is in the component (flood fill).
    HOL Light: `comp_squ_fill` (line 11019). -/
theorem comp_squ_fill (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hno : ∀ k, squ k ⊆ connectedComponentIn (complementCurve G.edges) x →
           ∀ e ∈ G.edges, ¬(e ⊆ closure (squ k))) :
    ∀ n, squ n ⊆ connectedComponentIn (complementCurve G.edges) x := by
  intro n; exact squ_induct G m n x hsqu hno

/-- Every square in a nonempty component has a nearby edge of G.
    HOL Light: `comp_squ_adj` (line 11062). -/
theorem comp_squ_adj (G : Segment) (m : ℤ × ℤ) (x : E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x) :
    ∃ p e, e ∈ G.edges ∧ e ⊆ closure (squ p) ∧
      squ p ⊆ connectedComponentIn (complementCurve G.edges) x := by
  by_contra h; push Not at h
  have hfill : ∀ n, squ n ⊆ connectedComponentIn
      (complementCurve G.edges) x :=
    comp_squ_fill G m x hsqu
      (fun k hk e he hsub => h k e he hsub hk)
  obtain ⟨e, heG⟩ := G.nonempty
  rcases G.all_edges e heG with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact h q _ heG (squ_closure_h q) (hfill q)
  · exact h q _ heG (squ_closure_v q) (hfill q)

/-! ## Along-segment analysis -/

/-- At a midpoint of a segment, the third edge through the point must
    equal one of the two.
    HOL Light: `midpoint_exclusion` (line 11119). -/
theorem midpoint_exclusion (G : Segment) (m : ℤ × ℤ)
    (e e' e'' : Set E2)
    (hG : e ∈ G.edges) (hG' : e' ∈ G.edges) (hG'' : e'' ∈ G.edges)
    (hne : e ≠ e')
    (he : pointI m ∈ closure e) (he' : pointI m ∈ closure e')
    (he'' : pointI m ∈ closure e'') :
    e'' = e ∨ e'' = e' := by
  open Classical in
  have he_i : e ∈ incidentEdges G.edges m :=
    (@Finset.mem_filter _ _
      (Classical.decPred _)).mpr ⟨hG, he⟩
  open Classical in
  have he'_i : e' ∈ incidentEdges G.edges m :=
    (@Finset.mem_filter _ _
      (Classical.decPred _)).mpr ⟨hG', he'⟩
  open Classical in
  have he''_i : e'' ∈ incidentEdges G.edges m :=
    (@Finset.mem_filter _ _
      (Classical.decPred _)).mpr ⟨hG'', he''⟩
  have hbd := G.degree_bound m
  unfold numClosure at hbd
  by_contra h; push Not at h; obtain ⟨hne1, hne2⟩ := h
  have hsub : {e, e', e''} ⊆ incidentEdges G.edges m :=
    Finset.insert_subset he_i
      (Finset.insert_subset he'_i
        (Finset.singleton_subset_iff.mpr he''_i))
  have hcard3 : ({e, e', e''} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · exact mt Finset.mem_singleton.mp hne2.symm
    · rw [Finset.mem_insert, Finset.mem_singleton]
      push Not; exact ⟨hne, hne1.symm⟩
  have hle : (incidentEdges G.edges m).card ≤ 2 := by
    have := G.degree_bound m
    unfold numClosure at this
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at this
    omega
  have h3le : 3 ≤ (incidentEdges G.edges m).card :=
    hcard3 ▸ Finset.card_le_card hsub
  omega

/-- General along-segment witness.
    HOL Light: `along_lemma6` (line 11261). -/
theorem along_lemma6 (G : Segment) (m : ℤ × ℤ) (x : E2)
    (e : Set E2)
    (hsqu : squ m ⊆ connectedComponentIn (complementCurve G.edges) x)
    (hv : vEdge m ∈ G.edges) (he : e ∈ G.edges)
    (hcl : pointI m ∈ closure e) :
    ∃ p, e ⊆ closure (squ p) ∧
      squ p ⊆ connectedComponentIn (complementCurve G.edges) x := by
  -- Helper: vEdges and hEdges are always distinct sets
  have hv_ne_h : ∀ a b : ℤ × ℤ, vEdge a ≠ hEdge b := by
    intro a b hab
    obtain ⟨z, hz⟩ := vEdge_nonempty a
    have hzh : z ∈ hEdge b := hab ▸ hz
    simp only [vEdge, hEdge, Set.mem_setOf_eq] at hz hzh
    have hlt : b.1 < a.1 := by
      exact_mod_cast (show (↑b.1 : ℝ) < ↑a.1 from
        by linarith [hz.1, hzh.1])
    have hge : (↑b.1 + 1 : ℝ) ≤ ↑a.1 := by
      have : b.1 + 1 ≤ a.1 := by omega
      exact_mod_cast this
    linarith [hz.1, hzh.2.1]
  rcases G.all_edges e he with ⟨m', rfl⟩ | ⟨m', rfl⟩
  · -- e = hEdge m'
    rw [pointI_mem_closure_hEdge] at hcl
    rcases hcl with ⟨h2, h1 | h1⟩
    · -- m' = m
      have hm' : m' = m := Prod.ext (by omega) h2.symm
      rw [hm']; exact ⟨m, squ_closure_h m, hsqu⟩
    · -- m' = left m (along_lemma5 pattern)
      have hm' : m' = left m :=
        Prod.ext (by simp only [left]; omega)
          (by simp only [left]; exact h2.symm)
      rw [hm'] at he ⊢
      -- along_lemma3: hEdge m ∉ G, vEdge(down m) ∉ G
      have hhm : hEdge m ∉ G.edges := by
        intro hh
        rcases midpoint_exclusion G m (vEdge m)
          (hEdge (left m)) (hEdge m) hv he hh
          (hv_ne_h m (left m))
          ((pointI_mem_closure_vEdge m m).mpr
            ⟨rfl, Or.inl rfl⟩)
          ((pointI_mem_closure_hEdge m (left m)).mpr
            ⟨rfl, Or.inr (by simp only [left, sub_add_cancel])⟩)
          ((pointI_mem_closure_hEdge m m).mpr
            ⟨rfl, Or.inl rfl⟩) with h | h
        · exact absurd h.symm (hv_ne_h m m)
        · exact absurd
            (congr_arg Prod.fst ((hEdge_inj _ _).mp h))
            (by simp only [left]; omega)
      have hvdm : vEdge (down m) ∉ G.edges := by
        intro hvd
        rcases midpoint_exclusion G m (vEdge m)
          (hEdge (left m)) (vEdge (down m)) hv he hvd
          (hv_ne_h m (left m))
          ((pointI_mem_closure_vEdge m m).mpr
            ⟨rfl, Or.inl rfl⟩)
          ((pointI_mem_closure_hEdge m (left m)).mpr
            ⟨rfl, Or.inr (by simp only [left, sub_add_cancel])⟩)
          ((pointI_mem_closure_vEdge m (down m)).mpr
            ⟨by simp [down],
              Or.inr (by simp [down])⟩) with h | h
        · exact absurd
            (congr_arg Prod.snd ((vEdge_inj _ _).mp h))
            (by simp [down])
        · exact absurd h (hv_ne_h (down m) (left m))
      -- Path: squ m → squ(down m) → squ(left(down m))
      have hd := comp_squ_down_rect G m x hsqu hhm
      rw [rectangle_h_decomp m] at hd
      have hdm : squ (down m) ⊆
          connectedComponentIn
            (complementCurve G.edges) x :=
        (Set.subset_union_left.trans
          Set.subset_union_left).trans hd
      have hl := comp_squ_left_rect G (down m) x hdm hvdm
      rw [rectangle_v_decomp (down m)] at hl
      have hldm : squ (left (down m)) ⊆
          connectedComponentIn
            (complementCurve G.edges) x :=
        (Set.subset_union_left.trans
          Set.subset_union_left).trans hl
      have hul : up (left (down m)) = left m := by
        ext <;> simp [up, left, down]
      exact ⟨left (down m),
        hul ▸ squ_closure_up_h (left (down m)), hldm⟩
  · -- e = vEdge m'
    rw [pointI_mem_closure_vEdge] at hcl
    rcases hcl with ⟨h1, h2 | h2⟩
    · -- m' = m
      have hm' : m' = m := Prod.ext (by omega) (by omega)
      rw [hm']; exact ⟨m, squ_closure_v m, hsqu⟩
    · -- m' = down m (along_lemma4 pattern)
      have hm' : m' = down m :=
        Prod.ext (by simp [down]; omega)
          (by simp [down]; omega)
      rw [hm'] at he ⊢
      -- along_lemma2: hEdge m ∉ G
      have hne : vEdge m ≠ vEdge (down m) := by
        intro h
        exact absurd
          (congr_arg Prod.snd ((vEdge_inj _ _).mp h))
          (by simp [down]; omega)
      have hhm : hEdge m ∉ G.edges := by
        intro hh
        rcases midpoint_exclusion G m (vEdge m)
          (vEdge (down m)) (hEdge m) hv he hh hne
          ((pointI_mem_closure_vEdge m m).mpr
            ⟨rfl, Or.inl rfl⟩)
          ((pointI_mem_closure_vEdge m (down m)).mpr
            ⟨by simp [down],
              Or.inr (by simp [down])⟩)
          ((pointI_mem_closure_hEdge m m).mpr
            ⟨rfl, Or.inl rfl⟩) with h | h
        · exact absurd h.symm (hv_ne_h m m)
        · exact absurd h.symm (hv_ne_h (down m) m)
      -- comp_squ_down_rect: squ(down m) ⊆ component
      have hd := comp_squ_down_rect G m x hsqu hhm
      rw [rectangle_h_decomp m] at hd
      exact ⟨down m, squ_closure_v (down m),
        (Set.subset_union_left.trans
          Set.subset_union_left).trans hd⟩

/-! ## Reflections -/

-- ── Involution properties ────────────────────────────────────────────

-- ── Continuity and homeomorphisms ────────────────────────────────────

-- ── Reflections on edges ─────────────────────────────────────────────

/-! ## IMAGE2 (lifting a map to act on sets of sets) -/

/-- Lifting a point-map to a set-of-sets map.
    HOL Light: `IMAGE2` (line 11655). -/
def IMAGE2 (f : E2 → E2) (U : Set (Set E2)) : Set (Set E2) :=
  (f '' ·) '' U

end
