import Lollipop.Lemma_8_4.Proof
import Lollipop.Topology.ComponentLifting
import Mathlib.Tactic
import Mathlib.Topology.Separation.Connected

/-!
# Carrier avoidance

A concrete lollipop carrier has empty interior.  This is the local geometric
fact needed by finite triple-contact avoidance: a finite list of translated
carriers cannot fill a nonempty open set of translation parameters.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd

open Set

namespace Lollipop

/-- The point opposite the stem anchor on the circle. -/
def opposite (L : Lollipop) : Point :=
  L.center - L.radial

theorem opposite_mem_circle (L : Lollipop) : opposite L ∈ L.circle := by
  unfold opposite
  change ‖(L.center - L.radial) - L.center‖ = ‖L.radial‖
  rw [show (L.center - L.radial) - L.center = -L.radial by module]
  simp

theorem anchor_ne_opposite (L : Lollipop) : L.anchor ≠ opposite L := by
  intro h
  apply L.radial_ne_zero
  have h' : L.center + L.radial = L.center - L.radial := by
    simpa [Lollipop.anchor, opposite] using h
  have htwo : (2 : ℝ) • L.radial = 0 := by
    calc
      (2 : ℝ) • L.radial = L.radial + L.radial := by module
      _ = (L.center + L.radial) - (L.center - L.radial) := by module
      _ = 0 := by
        rw [h']
        module
  rcases smul_eq_zero.mp htwo with htwoZero | hradial
  · norm_num at htwoZero
  · exact hradial

theorem circle_infinite (L : Lollipop) : L.circle.Infinite := by
  have hnontrivial : L.circle.Nontrivial :=
    ⟨L.anchor, L.anchor_mem_circle,
      opposite L, opposite_mem_circle L, anchor_ne_opposite L⟩
  exact L.isConnected_circle.isPreconnected.infinite_of_nontrivial hnontrivial

/-- A circle whose radius differs from `L.radius` meets `L.carrier` in a
finite set. -/
theorem circle_inter_carrier_finite_of_radius_ne
    (M L : Lollipop) (hradius : M.radius ≠ L.radius) :
    (M.circle ∩ L.carrier).Finite := by
  have hsphere : concreteSphere M ≠ concreteSphere L := by
    intro h
    exact hradius (congrArg EuclideanGeometry.Sphere.radius h)
  have hcc : (M.circle ∩ L.circle).Finite := by
    change (cc M L).Finite
    apply finite_of_forall_mem_eq_left_or_right
    intro a b x ha hb hx hab
    exact eq_or_eq_of_mem_cc_of_two_witnesses hsphere hab ha hb hx
  have hcr : (M.circle ∩ L.stem).Finite := by
    change (cr M L).Finite
    exact finite_circle_ray_intersection M L
  apply (hcc.union hcr).subset
  intro z hz
  change z ∈ M.circle ∧ (z ∈ L.circle ∨ z ∈ L.stem) at hz
  rcases hz with ⟨hzM, hzLcircle | hzLstem⟩
  · exact Or.inl ⟨hzM, hzLcircle⟩
  · exact Or.inr ⟨hzM, hzLstem⟩

/-- Every nonempty open set contains a point outside a fixed concrete
lollipop carrier. -/
theorem exists_mem_open_not_mem_carrier
    (L : Lollipop) {U : Set Point}
    (hUopen : IsOpen U) {x : Point} (hxU : x ∈ U) :
    ∃ z : Point, z ∈ U ∧ z ∉ L.carrier := by
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  let ρ : ℝ := min ε L.radius / 4
  have hminpos : 0 < min ε L.radius := lt_min hεpos L.radius_pos
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρltε : ρ < ε := by
    have hle := min_le_left ε L.radius
    dsimp [ρ]
    nlinarith
  have hρltRadius : ρ < L.radius := by
    have hle := min_le_right ε L.radius
    dsimp [ρ]
    nlinarith
  let M : Lollipop :=
    { center := x
      radial := ρ • L.unitRadial
      radial_ne_zero := smul_ne_zero (ne_of_gt hρpos) L.unitRadial_ne_zero }
  have hMradius : M.radius = ρ := by
    simp [M, Lollipop.radius, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρpos]
  have hcircleU : M.circle ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have hz' : ‖z - x‖ = ρ := by
      simpa [M, Lollipop.circle, hMradius] using hz
    simpa [dist_eq_norm, hz'] using hρltε
  have hMRadiusNe : M.radius ≠ L.radius := by
    rw [hMradius]
    exact ne_of_lt hρltRadius
  have hinterFinite : (M.circle ∩ L.carrier).Finite :=
    circle_inter_carrier_finite_of_radius_ne M L hMRadiusNe
  by_contra hno
  push Not at hno
  have hcircleSubset : M.circle ⊆ M.circle ∩ L.carrier := by
    intro z hz
    exact ⟨hz, hno z (hcircleU hz)⟩
  exact circle_infinite M (hinterFinite.subset hcircleSubset)

end Lollipop

end EndToEnd
end Concrete
end Lollipop


/-!
# Component-map surjectivity for one lollipop insertion

This module proves one non-Jordan part of the local insertion topology.  If a
closed old carrier `C` is enlarged to a set `K` contained in `C` plus one
lollipop carrier, then every connected component of `Cᶜ` still contains a
point of `Kᶜ`.  Equivalently, the inclusion-induced map

`ConnectedComponents Kᶜ -> ConnectedComponents Cᶜ`

is surjective.

This is the exact-surjectivity field needed by
`ComponentFibers.ExactOneComponentSplitData`; the remaining hard work is the
two-side active-fibre classifier.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace ComponentSurjectivity

open Set Function

/-- Complement inclusion induced by `C ⊆ K`. -/
def complementSubset {C K : Set Point} (hCK : C ⊆ K) :
    Kᶜ ⊆ Cᶜ :=
  fun _ hxK hxC => hxK (hCK hxC)

/-- Every newly inserted point that is not already in the old carrier lies in
one distinguished old complement component.  This is the non-separation part
of the local arc insertion proof: outside that active component, the insertion
cannot split anything. -/
def NewPartLocalized {C K : Set Point} (_hCK : C ⊆ K)
    (active : ConnectedComponents (Cᶜ : Set Point)) : Prop :=
  ∀ z : Point, z ∈ K → (hzC : z ∉ C) →
    ConnectedComponents.mk (⟨z, hzC⟩ : (Cᶜ : Set Point)) = active

/-- If the new part is localized in one old complement component, all inactive
old components have connected lifting automatically: use the old relative
connected component itself as the connected witness. -/
theorem inactiveConnectedLifting_of_newPartLocalized
    {C K : Set Point} (hCK : C ⊆ K)
    {active : ConnectedComponents (Cᶜ : Set Point)}
    (hloc : NewPartLocalized hCK active) :
    ComponentLifting.InactiveConnectedLifting
      (complementSubset hCK) active := by
  intro b hb x y hx hy _hxy
  let xOld : (Cᶜ : Set Point) :=
    ⟨x.1, complementSubset hCK x.2⟩
  let yOld : (Cᶜ : Set Point) :=
    ⟨y.1, complementSubset hCK y.2⟩
  have hxold : ConnectedComponents.mk xOld = b := by
    simpa [xOld, ComponentFibers.inclusion, complementSubset] using hx
  have hyold : ConnectedComponents.mk yOld = b := by
    simpa [yOld, ComponentFibers.inclusion, complementSubset] using hy
  let P : Set Point := connectedComponentIn Cᶜ x.1
  have hxC : x.1 ∈ Cᶜ := complementSubset hCK x.2
  have hxP : x.1 ∈ P := mem_connectedComponentIn hxC
  have hPconn : IsConnected P :=
    ⟨⟨x.1, hxP⟩, isPreconnected_connectedComponentIn⟩
  have hPS : P ⊆ Kᶜ := by
    intro z hzP hzK
    have hzC : z ∈ Cᶜ :=
      connectedComponentIn_subset Cᶜ x.1 hzP
    have hzx :
        ConnectedComponents.mk (⟨z, hzC⟩ : (Cᶜ : Set Point)) =
          ConnectedComponents.mk xOld :=
      ComponentLifting.connectedComponents_mk_eq_of_isConnected_subset
        hPconn (connectedComponentIn_subset Cᶜ x.1) hzP hxP
    have hzb : ConnectedComponents.mk (⟨z, hzC⟩ : (Cᶜ : Set Point)) = b :=
      hzx.trans hxold
    exact hb (hzb.symm.trans (hloc z hzK hzC))
  have hyP : y.1 ∈ P := by
    have hsame : ConnectedComponents.mk xOld = ConnectedComponents.mk yOld :=
      hxold.trans hyold.symm
    exact
      ComponentLifting.mem_connectedComponentIn_of_connectedComponents_mk_eq
        xOld yOld hsame
  exact ⟨P, hPconn, hPS, hxP, hyP⟩

/-- If the enlarged carrier differs from a closed old carrier by at most one
concrete lollipop, every old complementary component still contains a point
of the new complement. -/
theorem componentMap_surjective_of_closed_of_subset_union_carrier
    {C K : Set Point} (hCK : C ⊆ K) (hCclosed : IsClosed C)
    (L : Lollipop) (hKsub : K ⊆ C ∪ L.carrier) :
    Surjective
      (ComponentFibers.inclusionMap (complementSubset hCK)) := by
  intro c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  let U : Set Point := connectedComponentIn Cᶜ y.1
  have hyU : y.1 ∈ U :=
    mem_connectedComponentIn y.2
  have hUopen : IsOpen U :=
    IsOpen.connectedComponentIn hCclosed.isOpen_compl
  obtain ⟨z, hzU, hzL⟩ :=
    Lollipop.Concrete.EndToEnd.Lollipop.exists_mem_open_not_mem_carrier
      L hUopen hyU
  have hzC : z ∉ C :=
    connectedComponentIn_subset Cᶜ y.1 hzU
  have hzK : z ∉ K := by
    intro hz
    exact (hKsub hz).elim hzC hzL
  let x : (Kᶜ : Set Point) := ⟨z, hzK⟩
  let zOld : (Cᶜ : Set Point) := ⟨z, hzC⟩
  have hzy :
      ConnectedComponents.mk zOld = ConnectedComponents.mk y := by
    let yU : U := ⟨y.1, hyU⟩
    let zU : U := ⟨z, hzU⟩
    let j : U → (Cᶜ : Set Point) := fun w =>
      ⟨w.1, connectedComponentIn_subset Cᶜ y.1 w.2⟩
    have hj : Continuous j :=
      Continuous.subtype_mk continuous_subtype_val
        (fun w => connectedComponentIn_subset Cᶜ y.1 w.2)
    letI : PreconnectedSpace U :=
      Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hUcomp :
        ConnectedComponents.mk zU = ConnectedComponents.mk yU :=
      Subsingleton.elim _ _
    have hmap := congrArg hj.connectedComponentsMap hUcomp
    simpa [j, zU, yU, zOld] using hmap
  refine ⟨ConnectedComponents.mk x, ?_⟩
  rw [ComponentFibers.inclusionMap_mk]
  simpa [x, zOld, ComponentFibers.inclusion] using hzy

/-- Exact split data from the non-Jordan insertion ingredients already
available here, plus the still-hard active two-side classifier.  This is the
local target shape for each effective inserted carrier edge. -/
def exactOneComponentSplitDataOfConnectedLifting
    {C K : Set Point} (hCK : C ⊆ K) (hCclosed : IsClosed C)
    (L : Lollipop) (hKsub : K ⊆ C ∪ L.carrier)
    (active : ConnectedComponents (Cᶜ : Set Point))
    (activeClassifier :
      ComponentFibers.Fiber
        (ComponentFibers.inclusionMap (complementSubset hCK)) active →
          Fin 2)
    (active_injective : Injective activeClassifier)
    (hinactive :
      ComponentLifting.InactiveConnectedLifting
        (complementSubset hCK) active)
    (active_surjective : Surjective activeClassifier) :
    ComponentFibers.ExactOneComponentSplitData (complementSubset hCK) where
  toOneComponentSplitData :=
    ComponentLifting.oneComponentSplitDataOfConnectedLifting
      (complementSubset hCK) active activeClassifier active_injective
      hinactive
  componentMap_surjective :=
    componentMap_surjective_of_closed_of_subset_union_carrier
      hCK hCclosed L hKsub
  activeSide_surjective := active_surjective

/-- One-component split data with inactive fibres discharged from localization
of the new part.  Unlike the exact version, this only needs an injective
active classifier; it does not require both active sides to occur. -/
def oneComponentSplitDataOfLocalizedConnectedLifting
    {C K : Set Point} (hCK : C ⊆ K)
    (active : ConnectedComponents (Cᶜ : Set Point))
    (hloc : NewPartLocalized hCK active)
    (activeClassifier :
      ComponentFibers.Fiber
        (ComponentFibers.inclusionMap (complementSubset hCK)) active →
          Fin 2)
    (active_injective : Injective activeClassifier) :
    ComponentFibers.OneComponentSplitData (complementSubset hCK) :=
  ComponentLifting.oneComponentSplitDataOfConnectedLifting
    (complementSubset hCK) active activeClassifier active_injective
    (inactiveConnectedLifting_of_newPartLocalized hCK hloc)

/-- Exact split data with the inactive fibres discharged from localization of
the new part.  The only remaining genuinely planar input is the active
two-side classifier and its bijectivity. -/
def exactOneComponentSplitDataOfLocalizedConnectedLifting
    {C K : Set Point} (hCK : C ⊆ K) (hCclosed : IsClosed C)
    (L : Lollipop) (hKsub : K ⊆ C ∪ L.carrier)
    (active : ConnectedComponents (Cᶜ : Set Point))
    (hloc : NewPartLocalized hCK active)
    (activeClassifier :
      ComponentFibers.Fiber
        (ComponentFibers.inclusionMap (complementSubset hCK)) active →
          Fin 2)
    (active_injective : Injective activeClassifier)
    (active_surjective : Surjective activeClassifier) :
    ComponentFibers.ExactOneComponentSplitData (complementSubset hCK) :=
  exactOneComponentSplitDataOfConnectedLifting hCK hCclosed L hKsub
    active activeClassifier active_injective
    (inactiveConnectedLifting_of_newPartLocalized hCK hloc)
    active_surjective

end ComponentSurjectivity
end EndToEnd
end Concrete
end Lollipop
