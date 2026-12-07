import Lollipop.Lemma_7_2.Proof

/-!
# Lemma 7.3: the star-forest bound

A star-forest matrix has no positive entry whose row and column both contain
another positive entry (`LeafCondition`).  For such matrices the bound
`F(U) ≥ M(n)` is proved by induction on the number of empty columns:

* if every column has at most one positive entry, two of the four column sums
  lie in a common row (or one of them is zero), and `F(U)` dominates the cost of
  the column sums with that pair penalized;
* if some column has two positive entries and some column is empty, moving one
  entry of the first column to the empty column in the same row keeps the row
  sums and the entries, changes the two column squares by `-2u(c - u) ≤ 0`,
  preserves `LeafCondition`, and fills an empty column;
* otherwise the matrix is a row with three entries `a, b, c` and a column with
  two entries `d, e`, and `F(U) - cost(d, e, a + b, c) = 2(a + b)c - ab ≥ 0`
  when `c` is the largest of `a, b, c`.
-/

namespace Lollipop

open BigOperators

/-- Number of positive entries in row `i`. -/
def rowDeg (U : NatMatrix) (i : Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 => 0 < U i j).card

/-- Number of positive entries in column `j`. -/
def colDeg (U : NatMatrix) (j : Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => 0 < U i j).card

/-- No positive entry has both its row and its column of degree at least two. -/
def LeafCondition (U : NatMatrix) : Prop :=
  ∀ i j, 0 < U i j → 1 < rowDeg U i → 1 < colDeg U j → False

theorem leafCondition_of_starForest {U : NatMatrix}
    (h : IsSupportStarForest (supportOfNat U)) : LeafCondition U := by
  intro i j hij hrow hcol
  refine not_mem_of_one_lt_row_col_neighbors_of_starForest h ?_ ?_
    ((mem_supportOfNat_iff U (i, j)).2 hij)
  · have e : rowNeighbors (supportOfNat U) i = Finset.univ.filter (fun j' => 0 < U i j') := by
      ext j'; simp [rowNeighbors, mem_supportOfNat_iff]
    rw [e]; exact hrow
  · have e : colNeighbors (supportOfNat U) j = Finset.univ.filter (fun i' => 0 < U i' j) := by
      ext i'; simp [colNeighbors, mem_supportOfNat_iff]
    rw [e]; exact hcol

/-! ### The cost of a quadruple with a chosen penalized pair -/

/-- `M(n)` is at most `(3/2) Σ c_j² + 2 c_a c_b` for any quadruple of total `n`
and any two distinct positions `a, b`. -/
theorem concreteM_le_pair (c : Fin 4 → ℕ) {n : ℕ} (hsum : ∑ j, c j = n)
    {a b : Fin 4} (hab : a ≠ b) :
    concreteM n ≤ (3 / 2 : ℚ) * ∑ j, ((c j : ℕ) : ℚ) ^ 2 + 2 * (c a : ℚ) * c b := by
  rw [Fin.sum_univ_four] at hsum
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 0) (b := c 1) (c := c 2) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 0) (b := c 2) (c := c 1) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 0) (b := c 3) (c := c 1) (d := c 2) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 1) (b := c 0) (c := c 2) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 1) (b := c 2) (c := c 0) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 1) (b := c 3) (c := c 0) (d := c 2) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 2) (b := c 0) (c := c 1) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 2) (b := c 1) (c := c 0) (d := c 3) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 2) (b := c 3) (c := c 0) (d := c 1) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 3) (b := c 0) (c := c 1) (d := c 2) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 3) (b := c 1) (c := c 0) (d := c 2) (by omega)
    unfold quadCost at this; linarith
  · have := concreteM_le_quadCost_of_sum (n := n) (a := c 3) (b := c 2) (c := c 0) (d := c 1) (by omega)
    unfold quadCost at this; linarith

/-! ### Columns with at most one positive entry -/

private theorem cast_nonneg' (m : ℕ) : (0 : ℚ) ≤ m := Nat.cast_nonneg m

theorem rowSum_sq_ge_entries (U : NatMatrix) (i : Fin 3) :
    ∑ j, ((U i j : ℕ) : ℚ) ^ 2 ≤ (rowSum (matrixOfNat U) i) ^ 2 := by
  have h0 := cast_nonneg' (U i 0); have h1 := cast_nonneg' (U i 1)
  have h2 := cast_nonneg' (U i 2); have h3 := cast_nonneg' (U i 3)
  simp only [rowSum, matrixOfNat, Fin.sum_univ_four]
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
    mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]

theorem rowSum_sq_ge_pair (U : NatMatrix) (i : Fin 3) {a b : Fin 4} (hab : a ≠ b) :
    ∑ j, ((U i j : ℕ) : ℚ) ^ 2 + 2 * (U i a : ℚ) * U i b ≤ (rowSum (matrixOfNat U) i) ^ 2 := by
  have h0 := cast_nonneg' (U i 0); have h1 := cast_nonneg' (U i 1)
  have h2 := cast_nonneg' (U i 2); have h3 := cast_nonneg' (U i 3)
  simp only [rowSum, matrixOfNat, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
      mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]

/-- In a column with at most one positive entry, distinct entries have zero product. -/
theorem col_mul_eq_zero {U : NatMatrix} {j : Fin 4} (h : colDeg U j ≤ 1)
    {i i' : Fin 3} (hii' : i ≠ i') : (U i j : ℚ) * U i' j = 0 := by
  by_contra hne
  have hi : 0 < U i j := Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0]))
  have hi' : 0 < U i' j := Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0]))
  have : 1 < colDeg U j :=
    Finset.one_lt_card.2 ⟨i, by simp [hi], i', by simp [hi'], hii'⟩
  omega

theorem colSum_sq_eq_entries {U : NatMatrix} {j : Fin 4} (h : colDeg U j ≤ 1) :
    (colSum (matrixOfNat U) j) ^ 2 = ∑ i, ((U i j : ℕ) : ℚ) ^ 2 := by
  have h01 := col_mul_eq_zero h (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := col_mul_eq_zero h (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := col_mul_eq_zero h (show (1 : Fin 3) ≠ 2 by decide)
  simp only [colSum, matrixOfNat, Fin.sum_univ_three]
  linear_combination 2 * h01 + 2 * h02 + 2 * h12

theorem colSum_eq_entry {U : NatMatrix} {i : Fin 3} {j : Fin 4} (h : colDeg U j ≤ 1)
    (hij : 0 < U i j) : colSum (matrixOfNat U) j = U i j := by
  have hz : ∀ k, k ≠ i → U k j = 0 := by
    intro k hk
    have := col_mul_eq_zero h hk
    have hi : (U i j : ℚ) ≠ 0 := by exact_mod_cast hij.ne'
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hi
  simp only [colSum, matrixOfNat]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hz k hk]) (by simp)]

/-- If every column has at most one positive entry, `F(U) ≥ M(n)`. -/
theorem concreteM_le_of_colDeg_le_one (U : NatMatrix) (h : ∀ j, colDeg U j ≤ 1) :
    concreteM (matrixTotalNat U) ≤ matrixFNat U := by
  classical
  let c : Fin 4 → ℕ := fun j => ∑ i, U i j
  have hc : ∀ j, (c j : ℚ) = colSum (matrixOfNat U) j := by
    intro j; simp [c, colSum, matrixOfNat]
  have hsum : ∑ j, c j = matrixTotalNat U := by
    simp only [c, matrixTotalNat]; exact Finset.sum_comm
  -- `F(U) ≥ (3/2) Σ c_j² + 2 U i₀ a · U i₀ b` for every row `i₀` and `a ≠ b`
  have key : ∀ (i₀ : Fin 3) (a b : Fin 4), a ≠ b →
      (3 / 2 : ℚ) * ∑ j, ((c j : ℕ) : ℚ) ^ 2 + 2 * (U i₀ a : ℚ) * U i₀ b ≤ matrixFNat U := by
    intro i₀ a b hab
    have hrows : ∑ i, ∑ j, ((U i j : ℕ) : ℚ) ^ 2 + 2 * (U i₀ a : ℚ) * U i₀ b ≤
        ∑ i, (rowSum (matrixOfNat U) i) ^ 2 := by
      have hsplit := Finset.sum_erase_add Finset.univ
        (fun i => (rowSum (matrixOfNat U) i) ^ 2 - ∑ j, ((U i j : ℕ) : ℚ) ^ 2)
        (Finset.mem_univ i₀)
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
          ((rowSum (matrixOfNat U) i) ^ 2 - ∑ j, ((U i j : ℕ) : ℚ) ^ 2) :=
        Finset.sum_nonneg (fun i _ => sub_nonneg.2 (rowSum_sq_ge_entries U i))
      have hi₀ := rowSum_sq_ge_pair U i₀ hab
      have htot := Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun i => (rowSum (matrixOfNat U) i) ^ 2) (g := fun i => ∑ j, ((U i j : ℕ) : ℚ) ^ 2)
      linarith
    have hcols : ∑ i, ∑ j, ((U i j : ℕ) : ℚ) ^ 2 = ∑ j, ((c j : ℕ) : ℚ) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => by rw [hc j, colSum_sq_eq_entries (h j)])
    have hF : matrixFNat U = ∑ i, (rowSum (matrixOfNat U) i) ^ 2 +
        ∑ j, ((c j : ℕ) : ℚ) ^ 2 - (1 / 2 : ℚ) * ∑ i, ∑ j, ((U i j : ℕ) : ℚ) ^ 2 := by
      simp only [matrixFNat, matrixF, hc]; rfl
    rw [hF]
    linarith
  by_cases hempty : ∃ a, c a = 0
  · obtain ⟨a, ha⟩ := hempty
    obtain ⟨b, hab⟩ : ∃ b : Fin 4, a ≠ b := ⟨a + 1, by fin_cases a <;> decide⟩
    have hM := concreteM_le_pair c hsum hab
    have hk := key 0 a b hab
    have hprod : 0 ≤ 2 * (U 0 a : ℚ) * U 0 b := by positivity
    rw [ha] at hM
    simp at hM
    linarith
  · push Not at hempty
    have hpos : ∀ j, ∃ i, 0 < U i j := by
      intro j
      by_contra hno
      push Not at hno
      exact hempty j (Finset.sum_eq_zero (fun i _ => Nat.le_zero.1 (hno i)))
    choose ρ hρ using hpos
    obtain ⟨a, b, hab, hρab⟩ := Fintype.exists_ne_map_eq_of_card_lt ρ (by simp)
    have ha : (c a : ℚ) = U (ρ a) a := by rw [hc a, colSum_eq_entry (h a) (hρ a)]
    have hb : (c b : ℚ) = U (ρ a) b := by rw [hc b, hρab, colSum_eq_entry (h b) (hρ b)]
    have hM := concreteM_le_pair c hsum hab
    have hk := key (ρ a) a b hab
    rw [ha, hb] at hM
    linarith

/-! ### The spreading move -/

/-- Move the entry `(i, j)` to column `j'` of the same row. -/
def spreadMove (U : NatMatrix) (i : Fin 3) (j j' : Fin 4) : NatMatrix :=
  fun k l => if k = i ∧ l = j then 0 else if k = i ∧ l = j' then U i j else U k l

section Spread

variable {U : NatMatrix} {i : Fin 3} {j j' : Fin 4}

theorem spreadMove_cast (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) (k : Fin 3) (l : Fin 4) :
    ((spreadMove U i j j' k l : ℕ) : ℚ) = U k l + (if k = i ∧ l = j' then (U i j : ℚ) else 0) -
      (if k = i ∧ l = j then (U i j : ℚ) else 0) := by
  unfold spreadMove
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hjj']
  · by_cases h2 : k = i ∧ l = j'
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hjj'.symm, hcol]
    · simp [h1, h2]

theorem rowSum_spreadMove (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) (k : Fin 3) :
    rowSum (matrixOfNat (spreadMove U i j j')) k = rowSum (matrixOfNat U) k := by
  simp only [rowSum, matrixOfNat, spreadMove_cast hjj' hcol, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_and]
  by_cases hk : k = i <;> simp [hk]

theorem colSum_spreadMove (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) (l : Fin 4) :
    colSum (matrixOfNat (spreadMove U i j j')) l = colSum (matrixOfNat U) l +
      (if l = j' then (U i j : ℚ) else 0) - (if l = j then (U i j : ℚ) else 0) := by
  simp only [colSum, matrixOfNat, spreadMove_cast hjj' hcol, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  by_cases h1 : l = j'
  · subst h1
    simp [Ne.symm hjj']
  · by_cases h2 : l = j
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem entrySq_spreadMove (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) :
    ∑ k, ∑ l, ((spreadMove U i j j' k l : ℕ) : ℚ) ^ 2 = ∑ k, ∑ l, ((U k l : ℕ) : ℚ) ^ 2 := by
  have hpt : ∀ k l, ((spreadMove U i j j' k l : ℕ) : ℚ) ^ 2 = ((U k l : ℕ) : ℚ) ^ 2 +
      (if k = i ∧ l = j' then (U i j : ℚ) ^ 2 else 0) -
      (if k = i ∧ l = j then (U i j : ℚ) ^ 2 else 0) := by
    intro k l
    rw [spreadMove_cast hjj' hcol]
    by_cases h1 : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h1; simp [hjj']
    · by_cases h2 : k = i ∧ l = j'
      · obtain ⟨rfl, rfl⟩ := h2; simp [hjj'.symm, hcol]
      · simp [h1, h2]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_and]
  simp

/-- The spreading move does not increase `F`. -/
theorem matrixFNat_spreadMove_le (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) :
    matrixFNat (spreadMove U i j j') ≤ matrixFNat U := by
  have hcj : (U i j : ℚ) ≤ colSum (matrixOfNat U) j := by
    simp only [colSum, matrixOfNat]
    exact Finset.single_le_sum (f := fun k => ((U k j : ℕ) : ℚ))
      (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  have hcj' : colSum (matrixOfNat U) j' = 0 := by simp [colSum, matrixOfNat, hcol]
  have hcols : ∑ l, (colSum (matrixOfNat (spreadMove U i j j')) l) ^ 2 =
      ∑ l, (colSum (matrixOfNat U) l) ^ 2 + 2 * (U i j : ℚ) * (U i j - colSum (matrixOfNat U) j) := by
    simp only [colSum_spreadMove hjj' hcol]
    have hsplit : ∀ f : Fin 4 → ℚ, ∑ l, f l = f j + f j' + ∑ l ∈ (Finset.univ.erase j).erase j', f l := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hjj'.symm, Finset.mem_univ j'⟩)]
      ring
    rw [hsplit, hsplit (fun l => (colSum (matrixOfNat U) l) ^ 2)]
    have hrest : ∑ l ∈ (Finset.univ.erase j).erase j',
        (colSum (matrixOfNat U) l + (if l = j' then (U i j : ℚ) else 0) -
          (if l = j then (U i j : ℚ) else 0)) ^ 2 =
        ∑ l ∈ (Finset.univ.erase j).erase j', (colSum (matrixOfNat U) l) ^ 2 := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have h1 : l ≠ j' := (Finset.mem_erase.1 hl).1
      have h2 : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp [h1, h2]
    rw [hrest]
    simp [hjj', hjj'.symm, hcj']
    ring
  have he : ∑ k, ∑ l, (matrixOfNat (spreadMove U i j j') k l) ^ 2 =
      ∑ k, ∑ l, (matrixOfNat U k l) ^ 2 := entrySq_spreadMove hjj' hcol
  unfold matrixFNat matrixF
  rw [hcols, he]
  simp only [rowSum_spreadMove hjj' hcol]
  nlinarith [Nat.cast_nonneg (α := ℚ) (U i j)]

theorem matrixTotalNat_spreadMove (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) :
    matrixTotalNat (spreadMove U i j j') = matrixTotalNat U := by
  have h : ((matrixTotalNat (spreadMove U i j j') : ℕ) : ℚ) = matrixTotalNat U := by
    have hr := fun k => rowSum_spreadMove (i := i) hjj' hcol k
    simp only [matrixTotalNat, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by simpa [rowSum, matrixOfNat] using hr k)
  exact_mod_cast h

end Spread


/-! ### Preservation of the leaf condition and of nonempty columns -/

theorem filter_card_le_one {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop} [DecidablePred p]
    (a : α) (h : ∀ x, p x → x = a) : (Finset.univ.filter p).card ≤ 1 :=
  Finset.card_le_one.2 (fun x hx y hy => by
    rw [h x (Finset.mem_filter.1 hx).2, h y (Finset.mem_filter.1 hy).2])

/-- In a leaf-condition matrix, a row meeting a column of degree at least two
has no other positive entry. -/
theorem row_zero_of_leaf {U : NatMatrix} (hU : LeafCondition U) {i : Fin 3} {j : Fin 4}
    (hij : 0 < U i j) (hcol : 1 < colDeg U j) {l : Fin 4} (hl : l ≠ j) : U i l = 0 := by
  by_contra hne
  have hpos : 0 < U i l := Nat.pos_of_ne_zero hne
  exact hU i j hij (Finset.one_lt_card.2 ⟨j, by simp [hij], l, by simp [hpos], hl.symm⟩) hcol

theorem leafCondition_spreadMove {U : NatMatrix} (hU : LeafCondition U) {i : Fin 3} {j j' : Fin 4}
    (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) (hij : 0 < U i j) (hdeg : 1 < colDeg U j) :
    LeafCondition (spreadMove U i j j') := by
  intro k l hkl hrow hcolV
  by_cases hk : k = i
  · subst hk
    refine absurd hrow (not_lt.2 (filter_card_le_one j' (fun l' hl' => ?_)))
    by_contra hne
    have hl'j : l' ≠ j := by
      rintro rfl; simp [spreadMove] at hl'
    have : spreadMove U k j j' k l' = U k l' := by simp [spreadMove, hl'j, hne]
    rw [this, row_zero_of_leaf hU hij hdeg hl'j] at hl'
    exact lt_irrefl 0 hl'
  · have hrowEq : ∀ l', spreadMove U i j j' k l' = U k l' := fun l' => by simp [spreadMove, hk]
    have hl : l ≠ j' := by
      rintro rfl; rw [hrowEq, hcol] at hkl; exact lt_irrefl 0 hkl
    refine hU k l (by rwa [hrowEq] at hkl) (by simpa [rowDeg, hrowEq] using hrow) ?_
    refine lt_of_lt_of_le hcolV (Finset.card_le_card (fun k' hk' => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    unfold spreadMove at hk'
    split_ifs at hk' with h1 h2
    · exact absurd hk' (lt_irrefl 0)
    · exact absurd h2.2 hl
    · exact hk'

/-- Number of empty columns. -/
def emptyCols (U : NatMatrix) : ℕ :=
  (Finset.univ.filter fun l : Fin 4 => ∀ k, U k l = 0).card

theorem emptyCols_spreadMove_lt {U : NatMatrix} {i : Fin 3} {j j' : Fin 4}
    (hjj' : j ≠ j') (hcol : ∀ k, U k j' = 0) (hij : 0 < U i j) (hdeg : 1 < colDeg U j) :
    emptyCols (spreadMove U i j j') < emptyCols U := by
  obtain ⟨k₀, hk₀, hk₀i⟩ : ∃ k₀, 0 < U k₀ j ∧ k₀ ≠ i := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hdeg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_cases hai : a = i
    · exact ⟨b, hb, fun h => hab (hai.trans h.symm)⟩
    · exact ⟨a, ha, hai⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.2 ⟨j', by simp [hcol], ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    intro k
    by_cases hlj' : l = j'
    · subst hlj'; exact hcol k
    · by_cases hlj : l = j
      · subst hlj
        have := hl k₀
        simp [spreadMove, hk₀i] at this
        omega
      · have := hl k
        simpa [spreadMove, hlj, hlj'] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    exact ⟨i, by simp [spreadMove, hjj'.symm]; omega⟩

/-! ### The terminal shape -/

/-- The cost bound for a row with entries `a, b, c` and a column with entries
`d, e`. -/
theorem concreteM_le_five (a b c d e : ℕ) :
    concreteM (a + b + c + d + e) ≤
      (3 / 2 : ℚ) * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 + (e : ℚ) ^ 2) +
        2 * ((a : ℚ) * b + (b : ℚ) * c + (c : ℚ) * a) + 2 * (d : ℚ) * e := by
  have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a b with hab | hba
  all_goals first
    | (have hq := concreteM_le_quadCost_of_sum (n := a + b + c + d + e)
          (a := d) (b := e) (c := a + b) (d := c) (by omega)
       have h1 : (a : ℚ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
       have h2 : (b : ℚ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
       unfold quadCost at hq; push_cast at hq
       nlinarith [mul_le_mul_of_nonneg_right h1 hb, mul_nonneg ha hc, mul_nonneg hb hc])
    | (have hq := concreteM_le_quadCost_of_sum (n := a + b + c + d + e)
          (a := d) (b := e) (c := b + c) (d := a) (by omega)
       have h1 : (c : ℚ) ≤ a := by exact_mod_cast (show c ≤ a by omega)
       have h2 : (b : ℚ) ≤ a := by exact_mod_cast (show b ≤ a by omega)
       unfold quadCost at hq; push_cast at hq
       nlinarith [mul_le_mul_of_nonneg_right h1 hb, mul_nonneg ha hc, mul_nonneg ha hb])
    | (have hq := concreteM_le_quadCost_of_sum (n := a + b + c + d + e)
          (a := d) (b := e) (c := a + c) (d := b) (by omega)
       have h1 : (a : ℚ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
       have h2 : (c : ℚ) ≤ b := by exact_mod_cast (show c ≤ b by omega)
       unfold quadCost at hq; push_cast at hq
       nlinarith [mul_le_mul_of_nonneg_right h1 hc, mul_nonneg ha hb, mul_nonneg hb hc])

/-- The terminal shape in canonical position: row `0` holds `a, b, c` in the
first three columns, and column `3` holds `d, e` in rows `1, 2`. -/
theorem concreteM_le_canonical_terminal (U : NatMatrix) (h03 : U 0 3 = 0)
    (h1 : ∀ l, l ≠ 3 → U 1 l = 0) (h2 : ∀ l, l ≠ 3 → U 2 l = 0) :
    concreteM (matrixTotalNat U) ≤ matrixFNat U := by
  have e10 := h1 0 (by decide); have e11 := h1 1 (by decide); have e12 := h1 2 (by decide)
  have e20 := h2 0 (by decide); have e21 := h2 1 (by decide); have e22 := h2 2 (by decide)
  have htot : matrixTotalNat U = U 0 0 + U 0 1 + U 0 2 + U 1 3 + U 2 3 := by
    simp only [matrixTotalNat, Fin.sum_univ_three, Fin.sum_univ_four, h03, e10, e11, e12,
      e20, e21, e22]
    ring
  have hF : matrixFNat U =
      (3 / 2 : ℚ) * ((U 0 0 : ℚ) ^ 2 + (U 0 1 : ℚ) ^ 2 + (U 0 2 : ℚ) ^ 2 + (U 1 3 : ℚ) ^ 2 +
        (U 2 3 : ℚ) ^ 2) + 2 * ((U 0 0 : ℚ) * U 0 1 + (U 0 1 : ℚ) * U 0 2 + (U 0 2 : ℚ) * U 0 0) +
        2 * (U 1 3 : ℚ) * U 2 3 := by
    simp only [matrixFNat, matrixF, rowSum, colSum, matrixOfNat, Fin.sum_univ_three,
      Fin.sum_univ_four, h03, e10, e11, e12, e20, e21, e22]
    push_cast
    ring
  rw [htot, hF]
  exact concreteM_le_five _ _ _ _ _

/-- Permuting rows and columns changes neither `F` nor the total. -/
theorem matrixFNat_perm (U : NatMatrix) (er : Equiv.Perm (Fin 3)) (ec : Equiv.Perm (Fin 4)) :
    matrixFNat (fun k l => U (er k) (ec l)) = matrixFNat U ∧
      matrixTotalNat (fun k l => U (er k) (ec l)) = matrixTotalNat U := by
  have hrow : ∀ k, rowSum (matrixOfNat fun k l => U (er k) (ec l)) k =
      rowSum (matrixOfNat U) (er k) := fun k => by
    simp only [rowSum, matrixOfNat]
    exact Equiv.sum_comp ec (fun l => ((U (er k) l : ℕ) : ℚ))
  have hcol : ∀ l, colSum (matrixOfNat fun k l => U (er k) (ec l)) l =
      colSum (matrixOfNat U) (ec l) := fun l => by
    simp only [colSum, matrixOfNat]
    exact Equiv.sum_comp er (fun k => ((U k (ec l) : ℕ) : ℚ))
  constructor
  · simp only [matrixFNat, matrixF, hrow, hcol]
    rw [Equiv.sum_comp er (fun k => (rowSum (matrixOfNat U) k) ^ 2),
      Equiv.sum_comp ec (fun l => (colSum (matrixOfNat U) l) ^ 2)]
    congr 2
    simp only [matrixOfNat]
    rw [← Equiv.sum_comp er (fun k => ∑ l, ((U k l : ℕ) : ℚ) ^ 2)]
    exact Finset.sum_congr rfl (fun k _ =>
      (Equiv.sum_comp ec (fun l => ((U (er k) l : ℕ) : ℚ) ^ 2)))
  · simp only [matrixTotalNat]
    rw [← Equiv.sum_comp er (fun k => ∑ l, U k l)]
    exact Finset.sum_congr rfl (fun k _ => Equiv.sum_comp ec (fun l => U (er k) l))

/-- Three distinct rows exhaust `Fin 3`. -/
private theorem fin3_cases {p p' r : Fin 3} (h1 : p ≠ p') (h2 : r ≠ p) (h3 : r ≠ p')
    (k : Fin 3) : k = p ∨ k = p' ∨ k = r := by
  fin_cases p <;> fin_cases p' <;> fin_cases r <;> fin_cases k <;> simp_all

/-- The terminal case: every column is nonempty and some column has two
positive entries. -/
theorem concreteM_le_terminal {U : NatMatrix} (hU : LeafCondition U)
    (hne : ∀ l, ∃ k, 0 < U k l) {j₀ : Fin 4} (hdeg : 1 < colDeg U j₀) :
    concreteM (matrixTotalNat U) ≤ matrixFNat U := by
  obtain ⟨p, hp, p', hp', hpp'⟩ := Finset.one_lt_card.1 hdeg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
  obtain ⟨r, hrp, hrp'⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ p' := by
    fin_cases p <;> fin_cases p' <;> simp_all <;> decide
  have hzp : ∀ l, l ≠ j₀ → U p l = 0 := fun l hl => row_zero_of_leaf hU hp hdeg hl
  have hzp' : ∀ l, l ≠ j₀ → U p' l = 0 := fun l hl => row_zero_of_leaf hU hp' hdeg hl
  have hrpos : ∀ l, l ≠ j₀ → 0 < U r l := by
    intro l hl
    obtain ⟨k, hk⟩ := hne l
    rcases fin3_cases hpp' hrp hrp' k with rfl | rfl | rfl
    · rw [hzp l hl] at hk; exact absurd hk (lt_irrefl 0)
    · rw [hzp' l hl] at hk; exact absurd hk (lt_irrefl 0)
    · exact hk
  have hr0 : U r j₀ = 0 := by
    by_contra hne0
    obtain ⟨l₁, hl₁⟩ : ∃ l, l ≠ j₀ := ⟨j₀ + 1, by fin_cases j₀ <;> decide⟩
    obtain ⟨l₂, hl₂, hl₁₂⟩ : ∃ l, l ≠ j₀ ∧ l ≠ l₁ := by
      fin_cases j₀ <;> fin_cases l₁ <;> simp_all <;> decide
    exact hU r j₀ (Nat.pos_of_ne_zero hne0)
      (Finset.one_lt_card.2 ⟨l₁, by simp [hrpos l₁ hl₁], l₂, by simp [hrpos l₂ hl₂], hl₁₂.symm⟩)
      hdeg
  let er : Equiv.Perm (Fin 3) := Equiv.swap 0 r
  let ec : Equiv.Perm (Fin 4) := Equiv.swap 3 j₀
  let V : NatMatrix := fun k l => U (er k) (ec l)
  obtain ⟨hF, hT⟩ := matrixFNat_perm U er ec
  have hrow : ∀ k, k ≠ 0 → er k = p ∨ er k = p' := by
    intro k hk
    have : er k ≠ r := by
      intro h
      have : k = 0 := by
        have := congrArg er h
        simpa [er, Equiv.swap_apply_self] using this
      exact hk this
    rcases fin3_cases hpp' hrp hrp' (er k) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h this
  have hcolne : ∀ l, l ≠ 3 → ec l ≠ j₀ := by
    intro l hl h
    have : l = 3 := by
      have := congrArg ec h
      simpa [ec, Equiv.swap_apply_self] using this
    exact hl this
  have key := concreteM_le_canonical_terminal V
    (by simp [V, er, ec, hr0])
    (fun l hl => by
      rcases hrow 1 (by decide) with h | h <;> simp only [V, h]
      · exact hzp _ (hcolne l hl)
      · exact hzp' _ (hcolne l hl))
    (fun l hl => by
      rcases hrow 2 (by decide) with h | h <;> simp only [V, h]
      · exact hzp _ (hcolne l hl)
      · exact hzp' _ (hcolne l hl))
  rw [show matrixTotalNat V = matrixTotalNat U from hT,
    show matrixFNat V = matrixFNat U from hF] at key
  exact key

/-! ### Lemma 7.3 -/

/-- Every matrix satisfying the leaf condition, in particular every star-forest
matrix, has `F(U) ≥ M(n)`. -/
theorem concreteM_le_of_leafCondition :
    ∀ U : NatMatrix, LeafCondition U → concreteM (matrixTotalNat U) ≤ matrixFNat U := by
  intro U
  induction U using (measure emptyCols).wf.induction with
  | _ U ih =>
    intro hU
    by_cases hA : ∀ l, colDeg U l ≤ 1
    · exact concreteM_le_of_colDeg_le_one U hA
    push Not at hA
    obtain ⟨j₀, hj₀⟩ := hA
    by_cases hE : ∃ j', ∀ k, U k j' = 0
    · obtain ⟨j', hj'⟩ := hE
      obtain ⟨i, hi⟩ : ∃ i, 0 < U i j₀ := by
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_trans Nat.zero_lt_one hj₀)
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      have hjj' : j₀ ≠ j' := by rintro rfl; rw [hj' i] at hi; exact lt_irrefl 0 hi
      have hlt := emptyCols_spreadMove_lt hjj' hj' hi hj₀
      have hIH := ih _ hlt (leafCondition_spreadMove hU hjj' hj' hi hj₀)
      rw [matrixTotalNat_spreadMove hjj' hj'] at hIH
      exact le_trans hIH (matrixFNat_spreadMove_le hjj' hj')
    · push Not at hE
      exact concreteM_le_terminal hU (fun l => by
        obtain ⟨k, hk⟩ := hE l; exact ⟨k, Nat.pos_of_ne_zero hk⟩) hj₀

theorem starForestMinimum_proven : StarForestMinimumStatement :=
  fun U hstar => concreteM_le_of_leafCondition U (leafCondition_of_starForest hstar)

end Lollipop

namespace Lollipop.Manuscript.Lemma_7_3

/-- The statement of Lemma 7.3. -/
abbrev CoreStatement : Prop := StarForestMinimumStatement

theorem proof : CoreStatement := starForestMinimum_proven

end Lollipop.Manuscript.Lemma_7_3
