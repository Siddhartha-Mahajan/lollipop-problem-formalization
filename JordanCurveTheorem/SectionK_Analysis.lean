/- Copyright (c) 2025 LARA, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LARA, EPFL -/

import JordanCurveTheorem.SectionJ_PathConnectivity
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Section K: Analysis Infrastructure

Thin wrappers for the set-distance facts used by the Jordan-curve development.
-/

open Set Topology Metric

noncomputable section

/-- The distance between two sets, defined as the infimum of pairwise distances. -/
def setDist (K K' : Set E2') : ℝ :=
  sInf {r | ∃ p ∈ K, ∃ p' ∈ K', r = dist p p'}

/-- The set distance is a lower bound on every pairwise distance. -/
theorem setDist_le_dist {K K' : Set E2'} {p p' : E2'}
    (hp : p ∈ K) (hp' : p' ∈ K') : setDist K K' ≤ dist p p' :=
  csInf_le
    ⟨0, fun _ ⟨_, _, _, _, hr⟩ => hr ▸ dist_nonneg⟩
    ⟨p, hp, p', hp', rfl⟩

/-- Distance between two compact nonempty sets is attained. -/
theorem compact_distance {K K' : Set E2'}
    (hK : IsCompact K) (hK' : IsCompact K')
    (hKne : K.Nonempty) (hK'ne : K'.Nonempty) :
    ∃ p ∈ K, ∃ p' ∈ K', setDist K K' = dist p p' := by
  have hcont_inf : ContinuousOn (fun p => infDist p K') K :=
    (continuous_infDist_pt K').continuousOn
  obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hKne hcont_inf
  obtain ⟨p', hp', hd⟩ := hK'.exists_infDist_eq_dist hK'ne p
  refine ⟨p, hp, p', hp', le_antisymm (setDist_le_dist hp hp') ?_⟩
  unfold setDist
  apply le_csInf
  · exact ⟨dist p p', p, hp, p', hp', rfl⟩
  rintro _ ⟨q, hq, q', hq', rfl⟩
  calc
    dist p p' = infDist p K' := hd.symm
    _ ≤ infDist q K' := hpmin hq
    _ ≤ dist q q' := infDist_le_dist_of_mem hq'

end
