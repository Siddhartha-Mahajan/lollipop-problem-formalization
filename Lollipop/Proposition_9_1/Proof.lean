import Lollipop.Lemma_7_2.Proof

/-!
# Proposition 9.1: exact evaluation of `M(n)` and `S(n)`

For `n = 16k + r` with `0 ≤ r < 16`,
`32 M(n) = 15 n² + δ_r` and `32 S(n) = 33 n² - δ_r`, where `δ_r` is given by
`residueCorrection`.  Consequently `S(n) = ⌊33 n² / 32⌋ - χ(n)`, where
`χ(n) = 1` exactly when `n mod 16 ∈ {1, 2, 8, 14, 15}`.

The lower bound for `M(n)` rests on the identity
`32·cost(a,b,c,d) - 15n² = (5p - 3q)² + 8(a - b)² + 24(c - d)²` with
`p = a + b` and `q = c + d`; writing `p = 6k + t`, the first square is
`(8t - 3r)²`, and the parities of `a - b` and `c - d` are those of `t` and
`r - t`.  The upper bound evaluates the cost of `(3k,3k,5k,5k) + v_r`.
-/

namespace Lollipop

/-- The correction `δ_r` of Proposition 9.1. -/
def residueCorrection : ℕ → ℕ
  | 0 => 0 | 1 => 33 | 2 => 36 | 3 => 9 | 4 => 16 | 5 => 25 | 6 => 4 | 7 => 17
  | 8 => 32 | 9 => 17 | 10 => 4 | 11 => 25 | 12 => 16 | 13 => 9 | 14 => 36
  | 15 => 33 | _ => 0

/-- `χ(n) = 1` exactly when `n mod 16 ∈ {1, 2, 8, 14, 15}`. -/
def residueIndicator (n : ℕ) : ℕ :=
  if n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨ n % 16 = 14 ∨ n % 16 = 15 then 1 else 0

/-- The finite residue check behind the lower bound: for `r < 16` and every
integer `t`, `(8t - 3r)² + 8[t odd] + 24[r - t odd] ≥ δ_r`. -/
private theorem residue_lower (r : ℕ) (hr : r < 16) (t : ℤ) (ht : |8 * t - 3 * r| < 7) :
    (residueCorrection r : ℤ) ≤
      (8 * t - 3 * r) ^ 2 + 8 * (t % 2) + 24 * (((r : ℤ) - t) % 2) := by
  rw [abs_lt] at ht
  have ht0 : -1 ≤ t := by omega
  have ht1 : t ≤ 6 := by omega
  interval_cases r <;> interval_cases t <;> simp_all [residueCorrection]

/-- An odd integer has square at least one. -/
private theorem emod_two_le_sq (h : ℤ) : h % 2 ≤ h ^ 2 := by
  rcases Int.emod_two_eq_zero_or_one h with h0 | h1
  · rw [h0]; positivity
  · rw [h1]
    have : h ≠ 0 := by rintro rfl; simp at h1
    have := Int.one_le_abs this
    nlinarith [sq_abs h]

/-- Lower bound: every quadruple of total `n` has cost at least
`(15 n² + δ_{n mod 16}) / 32`. -/
theorem quadCost_lower {a b c d n : ℕ} (hsum : a + b + c + d = n) :
    ((15 * n ^ 2 + residueCorrection (n % 16) : ℕ) : ℚ) ≤
      32 * quadCost (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) := by
  set r := n % 16 with hr_def
  set k := n / 16
  have hn : n = 16 * k + r := (Nat.div_add_mod n 16).symm
  have hr : r < 16 := Nat.mod_lt _ (by norm_num)
  set t : ℤ := (a : ℤ) + b - 6 * k
  -- the integer identity
  have hid : (32 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) / 2 -
      15 * (n : ℤ) ^ 2 =
      (8 * t - 3 * r) ^ 2 + 8 * ((a : ℤ) - b) ^ 2 + 24 * ((c : ℤ) - d) ^ 2 := by
    have : (n : ℤ) = 16 * k + r := by exact_mod_cast hn
    have hcd : (c : ℤ) + d = n - a - b := by push_cast [← hsum]; ring
    rw [show (32 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) =
      2 * (16 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    have hd : (d : ℤ) = n - a - b - c := by linarith
    rw [hd, this]
    simp only [t]
    ring
  -- parities of `a - b` and `c - d`
  have hpar1 : ((a : ℤ) - b) % 2 = t % 2 := by
    simp only [t]; omega
  have hpar2 : ((c : ℤ) - d) % 2 = ((r : ℤ) - t) % 2 := by
    have : (c : ℤ) + d + a + b = 16 * k + r := by exact_mod_cast (by omega : c + d + a + b = 16 * k + r)
    simp only [t]; omega
  have hsq1 := emod_two_le_sq ((a : ℤ) - b)
  have hsq2 := emod_two_le_sq ((c : ℤ) - d)
  rw [hpar1] at hsq1
  rw [hpar2] at hsq2
  have hmain : (residueCorrection r : ℤ) ≤
      (8 * t - 3 * r) ^ 2 + 8 * ((a : ℤ) - b) ^ 2 + 24 * ((c : ℤ) - d) ^ 2 := by
    by_cases ht : |8 * t - 3 * r| < 7
    · have := residue_lower r hr t ht
      nlinarith
    · push Not at ht
      have h49 : (49 : ℤ) ≤ (8 * t - 3 * r) ^ 2 := by
        have := sq_abs (8 * t - 3 * (r : ℤ))
        nlinarith
      have hδ : (residueCorrection r : ℤ) ≤ 36 := by
        interval_cases r <;> simp [residueCorrection]
      nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - d)]
  have hz : ((15 * n ^ 2 + residueCorrection r : ℕ) : ℤ) ≤
      (32 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) / 2 := by
    push_cast; linarith
  have hq : (32 * quadCost (a : ℚ) b c d) =
      (((32 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) / 2 : ℤ) : ℚ) := by
    rw [show (32 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) =
      2 * (16 * ((3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 4 * a * b)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    unfold quadCost; push_cast; ring
  rw [hq]
  exact_mod_cast hz

/-- The optimal quadruple `(3k,3k,5k,5k) + v_r` of Table 1. -/
def residueOffset : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0,0,0,0) | 1 => (0,0,0,1) | 2 => (0,0,1,1) | 3 => (0,1,1,1)
  | 4 => (1,1,1,1) | 5 => (1,1,1,2) | 6 => (1,1,2,2) | 7 => (1,2,2,2)
  | 8 => (1,2,2,3) | 9 => (1,2,3,3) | 10 => (2,2,3,3) | 11 => (2,2,3,4)
  | 12 => (2,2,4,4) | 13 => (2,3,4,4) | 14 => (2,3,4,5) | 15 => (2,3,5,5)
  | _ => (0,0,0,0)

/-- Upper bound: the quadruple of Table 1 has total `n` and cost
`(15 n² + δ_r) / 32`. -/
theorem quadCost_table (k r : ℕ) (hr : r < 16) :
    (3 * k + (residueOffset r).1) + (3 * k + (residueOffset r).2.1) +
        (5 * k + (residueOffset r).2.2.1) + (5 * k + (residueOffset r).2.2.2) =
      16 * k + r ∧
    32 * quadCost ((3 * k + (residueOffset r).1 : ℕ) : ℚ)
        ((3 * k + (residueOffset r).2.1 : ℕ) : ℚ)
        ((5 * k + (residueOffset r).2.2.1 : ℕ) : ℚ)
        ((5 * k + (residueOffset r).2.2.2 : ℕ) : ℚ) =
      ((15 * (16 * k + r) ^ 2 + residueCorrection r : ℕ) : ℚ) := by
  interval_cases r <;>
    simp only [residueOffset, residueCorrection, quadCost] <;>
    exact ⟨by ring, by push_cast; ring⟩

/-- `32 M(n) = 15 n² + δ_{n mod 16}`. -/
theorem concreteM_closed (n : ℕ) :
    32 * concreteM n = ((15 * n ^ 2 + residueCorrection (n % 16) : ℕ) : ℚ) := by
  apply le_antisymm
  · obtain ⟨hsum, hcost⟩ := quadCost_table (n / 16) (n % 16) (Nat.mod_lt _ (by norm_num))
    have hn : 16 * (n / 16) + n % 16 = n := Nat.div_add_mod n 16
    rw [hn] at hsum hcost
    have := concreteM_le_quadCost_of_sum hsum
    linarith
  · have hlow : ((15 * n ^ 2 + residueCorrection (n % 16) : ℕ) : ℚ) / 32 ≤ concreteM n := by
      unfold concreteM
      refine Finset.le_inf' _ _ (fun q hq => ?_)
      have hs := quadEntry_sum_eq_of_mem hq
      have hsumN : ((q 0 : ℕ) + q 1 + q 2 + q 3) = n := by
        unfold quadEntry at hs; exact_mod_cast hs
      have := quadCost_lower hsumN
      unfold quadVecCost quadEntry
      linarith
    linarith

/-- `32 S(n) = 33 n² - δ_{n mod 16}`. -/
theorem concreteS_closed (n : ℕ) :
    32 * concreteS n = 33 * (n : ℚ) ^ 2 - residueCorrection (n % 16) := by
  rw [concreteS_eq_concreteM]
  have := concreteM_closed n
  push_cast at this
  linarith

/-- The floor form: `S(n) = ⌊33 n² / 32⌋ - χ(n)`. -/
theorem concreteS_floor (n : ℕ) :
    concreteS n = (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n := by
  set r := n % 16 with hr_def
  set k := n / 16
  have hn : (n : ℚ) = 16 * k + r := by exact_mod_cast (Nat.div_add_mod n 16).symm
  have hr : r < 16 := Nat.mod_lt _ (by norm_num)
  have hS : 32 * concreteS n = 33 * (n : ℚ) ^ 2 - residueCorrection r := concreteS_closed n
  -- the integer value of `S(n)`
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (33 * (r : ℚ) ^ 2 - residueCorrection r) = 32 * w := by
    refine ⟨(33 * (r : ℤ) ^ 2 - residueCorrection r) / 32, ?_⟩
    interval_cases r <;> norm_num [residueCorrection]
  set m : ℤ := 264 * k ^ 2 + 33 * k * r + w
  have hSm : concreteS n = m := by
    have : 32 * concreteS n = 32 * (m : ℚ) := by
      rw [hS, hn]; simp only [m]; push_cast; linear_combination hw
    linarith
  have hχ : (residueIndicator n : ℤ) * 32 ≤ residueCorrection r ∧
      (residueCorrection r : ℤ) < residueIndicator n * 32 + 32 := by
    have : residueIndicator n = residueIndicator r := by
      simp [residueIndicator, hr_def]
    rw [this]
    interval_cases r <;> simp [residueIndicator, residueCorrection]
  have hfloor : ⌊(33 * (n : ℚ) ^ 2) / 32⌋ = m + residueIndicator n := by
    rw [Int.floor_eq_iff]
    have h33 : 33 * (n : ℚ) ^ 2 = 32 * m + residueCorrection r := by
      rw [← hSm]; linarith
    rw [h33]
    obtain ⟨h1, h2⟩ := hχ
    have h1' : ((residueIndicator n : ℤ) : ℚ) * 32 ≤ (residueCorrection r : ℚ) := by
      exact_mod_cast h1
    have h2' : (residueCorrection r : ℚ) < ((residueIndicator n : ℤ) : ℚ) * 32 + 32 := by
      exact_mod_cast h2
    push_cast at h1' h2' ⊢
    constructor <;> linarith
  rw [hSm, hfloor]
  push_cast
  ring

end Lollipop

namespace Lollipop.Manuscript.Proposition_9_1

/-- The statement of Proposition 9.1. -/
def CoreStatement : Prop :=
  ∀ n : ℕ,
    32 * concreteM n = 15 * (n : ℚ) ^ 2 + residueCorrection (n % 16) ∧
    32 * TheoremOneManuscript.manuscriptS n =
      33 * (n : ℚ) ^ 2 - residueCorrection (n % 16) ∧
    TheoremOneManuscript.manuscriptS n =
      (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n

theorem proof : CoreStatement := fun n =>
  ⟨by have := concreteM_closed n; push_cast at this; exact this,
    concreteS_closed n, concreteS_floor n⟩

end Lollipop.Manuscript.Proposition_9_1
