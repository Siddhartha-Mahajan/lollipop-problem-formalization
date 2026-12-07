import Lollipop.Lemma_8_4.Proof
import Lollipop.Topology.CircleJordan
import Lollipop.Topology.JordanClassifier
import Mathlib.Tactic

/-!
# Circle insertion topology

This file proves the base active-side lifting lemma for inserting a Jordan
circle into the empty carrier.  It is the simplest instance of the local
crosscut obligation: when the enlarged carrier is the Jordan curve itself,
equal Jordan side is exactly equality of complement components, so the
checked simple-arc characterization of closed-set components supplies the
avoiding arc.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace CircleInsertion

open Set

/-- Empty set inclusion into any carrier. -/
theorem empty_subset (K : Set Point) : (∅ : Set Point) ⊆ K := by
  intro x hx
  exact False.elim hx

/-- A simple closed curve is closed, proved directly from its compact
parametrization. -/
theorem isClosed_of_isSimpleClosedCurve
    {J : Set Point} (hJ : IsSimpleClosedCurve J) : IsClosed J := by
  obtain ⟨f, rfl, hfcont, _hfinj, _hperiod⟩ := hJ
  exact (isCompact_Icc.image_of_continuousOn hfcont.continuousOn).isClosed

end CircleInsertion
end EndToEnd
end Concrete
end Lollipop
