import Lollipop.Lemma_8_4.Proof
import Lollipop.Topology.InsertionFiltration

/-!
# Reduction from localized filtrations to the fan-topology port

The remaining geometric topology can now be stated as a finite-filtration
problem.  For every ordered insertion, produce a localized edge filtration
whose length is bounded by the insertion-fan component count; in generic
position, produce an exact localized filtration whose length is exactly that
count.

This file proves that those localized-filtration statements imply the
`InsertionFan.FanTopologyPorts` package consumed by the concrete upper and
lower endpoints.
-/

noncomputable section
