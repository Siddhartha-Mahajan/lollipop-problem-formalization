import Lollipop.Theorem_1_1.Proof

/-!
Manuscript Theorem 1.1 (`thm:main`, exact lollipop formula): for every `n`,
`S(n) = ⌊33 n² / 32⌋ - χ(n)`, and the maximum number of regions of an
arrangement of `n` lollipops is `4 C(n,2) + S(n) + n + 1 =
⌊97 n² / 32⌋ - n + 1 - χ(n)`.  Every arrangement has finitely many regions.
-/

namespace Lollipop.Manuscript.Theorem_1_1

open Concrete Concrete.EndToEnd

def Statement : Prop :=
  ∀ n : ℕ,
    (∀ A : Arrangement n, Finite (ConnectedComponents (FreeSpace A))) ∧
    TheoremOneManuscript.manuscriptS n =
      (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n ∧
    IsGreatest
      (Set.range (fun A : Arrangement n => (regionCount A : ℚ)))
      (4 * ((n.choose 2 : ℕ) : ℚ) + TheoremOneManuscript.manuscriptS n + (n : ℚ) + 1) ∧
    4 * ((n.choose 2 : ℕ) : ℚ) + TheoremOneManuscript.manuscriptS n + (n : ℚ) + 1 =
      (⌊(97 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - n + 1 - residueIndicator n

theorem holds : Statement := proof

end Lollipop.Manuscript.Theorem_1_1
