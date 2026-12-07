import Lollipop.Topology.ConcreteMaximum
import Lollipop.Proposition_9_1.Proof

/-!
# Theorem 1.1: the exact lollipop formula

For every `n`, every arrangement of `n` lollipops has finitely many regions,
`S(n) = ⌊33 n² / 32⌋ - χ(n)`, the largest number of regions is
`4 C(n,2) + S(n) + n + 1`, and this number equals
`⌊97 n² / 32⌋ - n + 1 - χ(n)`.

Lollipops, their carriers, and the region count (the number of connected
components of the complement of the union of the carriers) are the concrete
definitions of `Lollipop.Concrete`; `S(n)` is the finite maximum
`TheoremOneManuscript.manuscriptS`, and `χ` is `residueIndicator`.
-/

namespace Lollipop.Manuscript.Theorem_1_1

open Concrete Concrete.EndToEnd

/-- The statement of Theorem 1.1. -/
def CoreStatement : Prop :=
  ∀ n : ℕ,
    (∀ A : Arrangement n, Finite (ConnectedComponents (FreeSpace A))) ∧
    TheoremOneManuscript.manuscriptS n =
      (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n ∧
    IsGreatest
      (Set.range (fun A : Arrangement n => (regionCount A : ℚ)))
      (4 * ((n.choose 2 : ℕ) : ℚ) + TheoremOneManuscript.manuscriptS n + (n : ℚ) + 1) ∧
    4 * ((n.choose 2 : ℕ) : ℚ) + TheoremOneManuscript.manuscriptS n + (n : ℚ) + 1 =
      (⌊(97 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - n + 1 - residueIndicator n

/-- `⌊97 n² / 32⌋ = 2 n² + ⌊33 n² / 32⌋`. -/
private theorem floor_97 (n : ℕ) :
    (⌊(97 * (n : ℚ) ^ 2) / 32⌋ : ℚ) = 2 * (n : ℚ) ^ 2 + ⌊(33 * (n : ℚ) ^ 2) / 32⌋ := by
  have h : (97 * (n : ℚ) ^ 2) / 32 = (33 * (n : ℚ) ^ 2) / 32 + ((2 * n ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.floor_add_intCast]
  push_cast; ring

theorem proof : CoreStatement := by
  intro n
  have hS : TheoremOneManuscript.manuscriptS n =
      (⌊(33 * (n : ℚ) ^ 2) / 32⌋ : ℚ) - residueIndicator n := concreteS_floor n
  refine ⟨fun A => MainTheorem.Topology.planarTopologyPorts.region_components_finite A,
    hS, MainTheorem.Final.lollipopMaximum_expanded n, ?_⟩
  rw [hS, floor_97, Nat.cast_choose_two]
  ring

end Lollipop.Manuscript.Theorem_1_1
