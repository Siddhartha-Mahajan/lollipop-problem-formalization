import Lollipop.Lemma_8_4.Proof
import Lollipop.Topology.ComponentSurjectivity
import Mathlib.Tactic

/-!
# Closed occupied sets for concrete arrangements

This file supplies the finite-union topology needed by the insertion split
route.  The old occupied carrier of any finite concrete arrangement is closed,
so the exact insertion-surjectivity lemma from `ComponentSurjectivity` applies
to the actual complement inclusion used by `Insertion.InsertionSplitChain`.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace OccupiedTopology

open Set

/-- The occupied set is a finite union of concrete lollipop carriers. -/
theorem occupied_eq_iUnion {n : ℕ} (A : Arrangement n) :
    occupied A = ⋃ i : Fin n, (A i).carrier := rfl

/-- Every finite concrete arrangement has a closed occupied carrier. -/
theorem isClosed_occupied {n : ℕ} (A : Arrangement n) :
    IsClosed (occupied A) := by
  rw [occupied_eq_iUnion]
  exact isClosed_iUnion_of_finite fun i => Lollipop.isClosed_carrier (A i)

end OccupiedTopology
end EndToEnd
end Concrete
end Lollipop
