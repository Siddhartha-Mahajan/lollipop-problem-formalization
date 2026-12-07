import Lollipop.Theorem_4_1.Proof

/-!
Manuscript Theorem 4.1 (`thm:colored`, sharp colored Turán theorem): if `D` is
`K₄`-free and `E` is `K₅`-free on the same `n`-vertex set, then
`|D| + |E| + |D ∩ E| ≤ S(n)`, and for every `n` equality is attained.

The two graphs are encoded by a four-coloring of the pairs (`ColoredGraph`):
`D` consists of the colors `B, X` and `E` of the colors `A, X`, with weights
`0, 1, 1, 3`, so that `orderedColorWeight / 2 = |D| + |E| + |D ∩ E|`.
-/

namespace Lollipop.Manuscript.Theorem_4_1

universe u

open TheoremOneEndToEnd

def Statement : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (C : ColoredGraph V),
      C.DGraph.CliqueFree 4 → C.EGraph.CliqueFree 5 →
        C.orderedColorWeight / 2 ≤ TheoremOneManuscript.manuscriptS (Fintype.card V)) ∧
  ∀ n : ℕ, ∃ C : ColoredGraph (Fin n),
    C.DGraph.CliqueFree 4 ∧ C.EGraph.CliqueFree 5 ∧
    C.orderedColorWeight / 2 = TheoremOneManuscript.manuscriptS n

theorem holds : Statement.{u} := proof

end Lollipop.Manuscript.Theorem_4_1
