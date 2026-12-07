import Lollipop.Proposition_9_1.Proof

/-!
Manuscript Proposition 9.1 (`prop:exactS`): for `n = 16k + r`,
`32 M(n) = 15 n² + δ_r` and `32 S(n) = 33 n² - δ_r`; in particular
`S(n) = ⌊33 n² / 32⌋ - χ(n)`.
-/

namespace Lollipop.Manuscript.Proposition_9_1

def Statement : Prop :=
  ∀ n : ℕ,
    32 * concreteM n = 15 * (n : ℚ) ^ 2 + residueCorrection (n % 16) ∧
    32 * TheoremOneManuscript.manuscriptS n =
      33 * (n : ℚ) ^ 2 - residueCorrection (n % 16) ∧
    TheoremOneManuscript.manuscriptS n =
      (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n

theorem holds : Statement := proof

end Lollipop.Manuscript.Proposition_9_1
