import Lollipop.Proposition_2_1.Proof
import Lollipop.Proposition_8_1.Proof
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The corrected local blow-up family

This file formalizes the algebraic core of the replacement for the false
`Phi_t` orbit in the manuscript.  For `0 ≤ t ≤ 1/4`, the family is

* center `c_t = (3t,3t)`,
* radial vector `v_t = (1-t^2,-2t)`,
* radius `r_t = 1+t^2`,
* stem points `c_t + q v_t` with `q ≥ 1`.

The theorems below check the radial identity, the two strict circle-circle
inequalities, the anchor signs and derivative bounds for the two mixed
components, and the explicit accepted parameters for the unique stem-stem
intersection.  These are the scalar inequalities used in the corrected
manuscript proof of the local `2+1+0+1=4` crossing count.
-/

namespace Lollipop
namespace TheoremOneManuscript
namespace PrimitiveGeometry
namespace PolynomialBlowUp

noncomputable section

/-- Center of the corrected polynomial family. -/
def center (t : ℝ) : R2 := point2 (3 * t) (3 * t)

/-- Radial vector and stem direction of the corrected polynomial family. -/
def vector (t : ℝ) : R2 := point2 (1 - t ^ 2) (-2 * t)

/-- Radius of the corrected polynomial family. -/
def radius (t : ℝ) : ℝ := 1 + t ^ 2

/-- Anchor of the corrected polynomial family. -/
def anchor (t : ℝ) : R2 := center t + vector t

/-- A point on the supporting stem line, using the center-based parameter. -/
def stemPoint (t q : ℝ) : R2 := center t + q • vector t

/-- Coordinate form of the radial identity in the primitive geometry model. -/
theorem normSq2_vector (t : ℝ) :
    TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2 (vector t) = radius t ^ 2 := by
  unfold vector radius point2
  unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2
  ring

/-- The family radius is positive for every real parameter. -/
theorem radius_pos (t : ℝ) : 0 < radius t := by
  unfold radius
  positivity

/-- The polynomial anchor lies on its polynomial circle. -/
theorem anchor_mem_circleSet (t : ℝ) :
    anchor t ∈ circleSet (center t) (radius t) := by
  unfold anchor center vector radius circleSet
  unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2 point2
  simp [Pi.add_apply, Pi.sub_apply]
  ring

/-- The polynomial stem direction never vanishes. -/
theorem vector_ne_zero (t : ℝ) : vector t ≠ 0 := by
  intro hzero
  have hnorm := normSq2_vector t
  rw [hzero] at hnorm
  have hsq : radius t ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (radius_pos t))
  apply hsq
  simpa [TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2,
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2] using hnorm.symm

/-- The corrected family as an actual primitive Euclidean lollipop. -/
def lollipop (t : ℝ) : EuclideanLollipop where
  center := PolynomialBlowUp.center t
  radius := PolynomialBlowUp.radius t
  radius_pos := radius_pos t
  anchor := PolynomialBlowUp.anchor t
  rayDirection := vector t
  rayDirection_ne_zero := vector_ne_zero t
  anchor_on_circle := anchor_mem_circleSet t
  normalizedDirection := 0
  normalizedDirection_nonneg := by norm_num
  normalizedDirection_lt_one := by norm_num

/-- The polynomial used for the stem of `Γ_s` against the circle of `Γ_t`. -/
def F (s t q : ℝ) : ℝ :=
  (3 * s + q * (1 - s ^ 2) - 3 * t) ^ 2 +
    (3 * s - 2 * s * q - 3 * t) ^ 2 - (1 + t ^ 2) ^ 2

/-- The polynomial used for the stem of `Γ_t` against the circle of `Γ_s`. -/
def G (s t q : ℝ) : ℝ :=
  (3 * t + q * (1 - t ^ 2) - 3 * s) ^ 2 +
    (3 * t - 2 * t * q - 3 * s) ^ 2 - (1 + s ^ 2) ^ 2

/-- `F` is exactly the squared-distance circle equation along the `s` stem. -/
theorem F_eq_geometry (s t q : ℝ) :
    F s t q =
      TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
        (stemPoint s q) (center t) - radius t ^ 2 := by
  unfold F stemPoint center vector radius point2
  unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  ring

/-- `G` is exactly the squared-distance circle equation along the `t` stem. -/
theorem G_eq_geometry (s t q : ℝ) :
    G s t q =
      TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
        (stemPoint t q) (center s) - radius s ^ 2 := by
  unfold G stemPoint center vector radius point2
  unfold TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  ring

/-- The positive factor in the value `F(s,t,1)`. -/
def B (s t : ℝ) : ℝ :=
  6 + 8 * s - 16 * t - 6 * s ^ 2 +
    s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3

/-- The positive factor in the value `G(s,t,1)`. -/
def C (s t : ℝ) : ℝ :=
  6 - 16 * s + 8 * t - 6 * t ^ 2 +
    s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3

/-- Exact anchor-value factorization for the first mixed component. -/
theorem F_one (s t : ℝ) : F s t 1 = -(t - s) * B s t := by
  unfold F B
  ring

/-- Exact anchor-value factorization for the reverse mixed component. -/
theorem G_one (s t : ℝ) : G s t 1 = (t - s) * C s t := by
  unfold G C
  ring

/-- Half of the derivative of `F` at the anchor. -/
def FhalfDerivativeAtOne (s t : ℝ) : ℝ :=
  (1 + s ^ 2) ^ 2 - 3 * (t - s) * (1 - 2 * s - s ^ 2)

/-- Half of the derivative of `G` at the anchor. -/
def GhalfDerivativeAtOne (s t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ 2 + 3 * (t - s) * (1 - 2 * t - t ^ 2)

private theorem parameter_square_bounds
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    s ^ 2 ≤ (1 : ℝ) / 16 ∧ t ^ 2 ≤ (1 : ℝ) / 16 ∧
      s * t ≤ (1 : ℝ) / 16 := by
  have hsle : s ≤ (1 : ℝ) / 4 := le_trans (le_of_lt hst) ht
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hsprod :
      0 ≤ ((1 : ℝ) / 4 - s) * ((1 : ℝ) / 4 + s) :=
    mul_nonneg (sub_nonneg.mpr hsle) (by positivity)
  have htprod :
      0 ≤ ((1 : ℝ) / 4 - t) * ((1 : ℝ) / 4 + t) :=
    mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have hstprod : 0 ≤ (s - t) ^ 2 := sq_nonneg (s - t)
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The strict two-circle inequalities for `0 ≤ s < t ≤ 1/4`. -/
theorem circle_strict_inequalities
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    (t - s) ^ 2 * (s + t) ^ 2 < 18 * (t - s) ^ 2 ∧
      18 * (t - s) ^ 2 < (2 + s ^ 2 + t ^ 2) ^ 2 := by
  have hdelta : 0 < t - s := sub_pos.mpr hst
  have hsle : s ≤ (1 : ℝ) / 4 := le_trans (le_of_lt hst) ht
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hsum_nonneg : 0 ≤ s + t := by positivity
  have hsum_le : s + t ≤ (1 : ℝ) / 2 := by nlinarith
  have hsumprod :
      0 ≤ ((1 : ℝ) / 2 - (s + t)) * ((1 : ℝ) / 2 + (s + t)) :=
    mul_nonneg (sub_nonneg.mpr hsum_le) (by positivity)
  have hdelta_le : t - s ≤ (1 : ℝ) / 4 := by nlinarith
  have hdeltaprod :
      0 ≤ ((1 : ℝ) / 4 - (t - s)) * ((1 : ℝ) / 4 + (t - s)) :=
    mul_nonneg (sub_nonneg.mpr hdelta_le) (by positivity)
  have hdelta_sq_pos : 0 < (t - s) ^ 2 := sq_pos_of_pos hdelta
  constructor
  · have hcoef : (s + t) ^ 2 < (18 : ℝ) := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hcoef hdelta_sq_pos
    nlinarith
  · have hnonneg : 0 ≤ s ^ 2 + t ^ 2 := by positivity
    have hrad_sq : 4 ≤ (2 + s ^ 2 + t ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (s ^ 2 + t ^ 2)]
    nlinarith

/-- Uniform lower bound for the factor in `F(s,t,1)`. -/
theorem B_lower
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    (13 : ℝ) / 8 ≤ B s t := by
  rcases parameter_square_bounds hs hst ht with ⟨hs2, _ht2, _hstp⟩
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hs2t : 0 ≤ s ^ 2 * t := by positivity
  have hst2 : 0 ≤ s * t ^ 2 := by positivity
  have ht3 : 0 ≤ t ^ 3 := by positivity
  unfold B
  nlinarith

/-- Uniform strict lower bound for the factor in `G(s,t,1)`. -/
theorem C_lower
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    (29 : ℝ) / 8 < C s t := by
  rcases parameter_square_bounds hs hst ht with ⟨_hs2, ht2, _hstp⟩
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hs2t : 0 ≤ s ^ 2 * t := by positivity
  have hst2 : 0 ≤ s * t ^ 2 := by positivity
  have ht3 : 0 ≤ t ^ 3 := by positivity
  unfold C
  nlinarith

/-- The first stem anchor lies strictly inside the later circle. -/
theorem F_one_neg
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    F s t 1 < 0 := by
  rw [F_one]
  have hdelta : 0 < t - s := sub_pos.mpr hst
  have hB : 0 < B s t := lt_of_lt_of_le (by norm_num) (B_lower hs hst ht)
  nlinarith [mul_pos hdelta hB]

/-- The reverse stem anchor lies strictly outside the earlier circle. -/
theorem G_one_pos
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    0 < G s t 1 := by
  rw [G_one]
  have hdelta : 0 < t - s := sub_pos.mpr hst
  have hC : 0 < C s t := lt_trans (by norm_num) (C_lower hs hst ht)
  exact mul_pos hdelta hC

/-- Uniform positive derivative bound for the accepted mixed component. -/
theorem FhalfDerivativeAtOne_lower
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    (1 : ℝ) / 4 ≤ FhalfDerivativeAtOne s t := by
  have hdelta0 : 0 ≤ t - s := le_of_lt (sub_pos.mpr hst)
  have hdelta_le : t - s ≤ (1 : ℝ) / 4 := by nlinarith
  have hnonneg : 0 ≤ 2 * s + s ^ 2 := by positivity
  have hprod : 0 ≤ (t - s) * (2 * s + s ^ 2) :=
    mul_nonneg hdelta0 hnonneg
  have hsquare : 1 ≤ (1 + s ^ 2) ^ 2 := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  unfold FhalfDerivativeAtOne
  nlinarith

/-- The reverse mixed component is already increasing at its anchor. -/
theorem GhalfDerivativeAtOne_pos
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    0 < GhalfDerivativeAtOne s t := by
  rcases parameter_square_bounds hs hst ht with ⟨_hs2, ht2, _hstp⟩
  have hdelta : 0 < t - s := sub_pos.mpr hst
  have hfactor : (7 : ℝ) / 16 ≤ 1 - 2 * t - t ^ 2 := by
    nlinarith
  have hfactor0 : 0 ≤ 1 - 2 * t - t ^ 2 := le_trans (by norm_num) hfactor
  have hprod : 0 ≤ 3 * (t - s) * (1 - 2 * t - t ^ 2) := by positivity
  have hsq : 0 < (1 + t ^ 2) ^ 2 := by positivity
  unfold GhalfDerivativeAtOne
  nlinarith

/-- Determinant of the two polynomial stem directions. -/
theorem direction_determinant (s t : ℝ) :
    (1 - s ^ 2) * (-2 * t) - (-2 * s) * (1 - t ^ 2) =
      2 * (s - t) * (1 + s * t) := by
  ring

/-- The stem directions are nonparallel for distinct ordered parameters. -/
theorem direction_determinant_ne_zero
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    2 * (s - t) * (1 + s * t) ≠ 0 := by
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hleft : s - t < 0 := sub_neg.mpr hst
  have hright : 0 < 1 + s * t := by positivity
  have hneg_left : 2 * (s - t) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hleft
  have hneg : 2 * (s - t) * (1 + s * t) < 0 :=
    mul_neg_of_neg_of_pos hneg_left hright
  exact ne_of_lt hneg

/-- Center-based parameter of the intersection on the `s` stem. -/
def lambda (s t : ℝ) : ℝ :=
  3 * (1 + 2 * t - t ^ 2) / (2 * (1 + s * t))

/-- Center-based parameter of the intersection on the `t` stem. -/
def mu (s t : ℝ) : ℝ :=
  3 * (1 + 2 * s - s ^ 2) / (2 * (1 + s * t))

/-- The intersection lies strictly beyond the anchor on the `s` stem. -/
theorem one_lt_lambda
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    1 < lambda s t := by
  rcases parameter_square_bounds hs hst ht with ⟨_hs2, ht2, hstp⟩
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hden : 0 < 2 * (1 + s * t) := by positivity
  unfold lambda
  rw [lt_div_iff₀ hden]
  nlinarith

/-- The intersection lies strictly beyond the anchor on the `t` stem. -/
theorem one_lt_mu
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    1 < mu s t := by
  rcases parameter_square_bounds hs hst ht with ⟨hs2, _ht2, hstp⟩
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hden : 0 < 2 * (1 + s * t) := by positivity
  unfold mu
  rw [lt_div_iff₀ hden]
  nlinarith

/-- The complete scalar package used by the corrected local crossing proof. -/
theorem corrected_local_pair_data
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    ((t - s) ^ 2 * (s + t) ^ 2 < 18 * (t - s) ^ 2 ∧
      18 * (t - s) ^ 2 < (2 + s ^ 2 + t ^ 2) ^ 2) ∧
    F s t 1 < 0 ∧
    (1 : ℝ) / 4 ≤ FhalfDerivativeAtOne s t ∧
    0 < G s t 1 ∧
    0 < GhalfDerivativeAtOne s t ∧
    2 * (s - t) * (1 + s * t) ≠ 0 ∧
    1 < lambda s t ∧
    1 < mu s t := by
  refine ⟨circle_strict_inequalities hs hst ht, ?_⟩
  refine ⟨F_one_neg hs hst ht, ?_⟩
  refine ⟨FhalfDerivativeAtOne_lower hs hst ht, ?_⟩
  refine ⟨G_one_pos hs hst ht, ?_⟩
  refine ⟨GhalfDerivativeAtOne_pos hs hst ht, ?_⟩
  refine ⟨direction_determinant_ne_zero hs hst, ?_⟩
  exact ⟨one_lt_lambda hs hst ht, one_lt_mu hs hst ht⟩

end

end PolynomialBlowUp
end PrimitiveGeometry
end TheoremOneManuscript
end Lollipop

/-!
# Corrected polynomial four-crossing family

For `0 ≤ t ≤ 1/4`, put

`c(t) = (3t,3t)`, `v(t) = (1-t²,-2t)`.

The identity `‖v(t)‖ = 1+t²` makes this a concrete radial lollipop without any
square roots.  Distinct ordered parameters satisfy the strict chamber
`2+1+0+1=4`.
-/

noncomputable section

namespace Lollipop
namespace Concrete
namespace EndToEnd
namespace Lower
namespace PolynomialFamily

open Set

namespace PB

export TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp
  (anchor center corrected_local_pair_data direction_determinant F
    F_eq_geometry G G_eq_geometry GhalfDerivativeAtOne lambda mu
    normSq2_vector radius radius_pos vector vector_ne_zero)

end PB

/-- Concrete version of the corrected polynomial family. -/
def member (t : ℝ) : Lollipop where
  center := R2.toPoint (PB.center t)
  radial := R2.toPoint (PB.vector t)
  radial_ne_zero := by
    intro h
    apply PB.vector_ne_zero t
    have := congrArg R2.ofPoint h
    have hzero : R2.ofPoint (0 : Point) = (0 : R2) := by
      ext i
      rfl
    rwa [hzero] at this

@[simp] theorem local_center (t : ℝ) :
    (member t).center = R2.toPoint (PB.center t) := rfl

@[simp] theorem local_radial (t : ℝ) :
    (member t).radial = R2.toPoint (PB.vector t) := rfl

/-- The radius is the polynomial `1+t²`. -/
@[simp] theorem local_radius (t : ℝ) :
    (member t).radius = PB.radius t := by
  have hsq := PB.normSq2_vector t
  have hnonneg : 0 ≤ (member t).radius := norm_nonneg _
  have hpos := PB.radius_pos t
  have hsquare : (member t).radius ^ 2 = PB.radius t ^ 2 := by
    rw [Lollipop.radius, local_radial, R2.norm_sq_toPoint]
    exact hsq
  nlinarith

/-- Unit direction is the polynomial vector divided by `1+t²`. -/
@[simp] theorem local_unitRadial (t : ℝ) :
    (member t).unitRadial =
      (PB.radius t)⁻¹ • R2.toPoint (PB.vector t) := by
  simp [Lollipop.unitRadial, local_radius, local_radial]

@[simp] theorem local_anchor (t : ℝ) :
    (member t).anchor = R2.toPoint (PB.anchor t) := by
  simp [Lollipop.anchor, member, PB.anchor, R2.toPoint_add]

/-- The family starts at the standard unit lollipop. -/
@[simp] theorem local_zero : member 0 = standardLollipop := by
  ext <;>
    simp [member, standardLollipop, PB.center, PB.vector,
      TheoremOneManuscript.PrimitiveGeometry.point2]

/-- Polynomial continuity of the family in center/radial coordinates. -/
theorem continuous_local : Continuous member := by
  rw [continuous_induced_rng]
  change Continuous (fun t : ℝ =>
    (R2.toPoint (PB.center t), R2.toPoint (PB.vector t)))
  have hc : Continuous (fun t : ℝ => R2.toPoint (PB.center t)) := by
    unfold R2.toPoint TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.center
      TheoremOneManuscript.PrimitiveGeometry.point2
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).comp
      (continuous_pi (by
        intro i
        fin_cases i <;> simp <;> fun_prop))
  have hv : Continuous (fun t : ℝ => R2.toPoint (PB.vector t)) := by
    unfold R2.toPoint TheoremOneManuscript.PrimitiveGeometry.toEuclideanR2
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.vector
      TheoremOneManuscript.PrimitiveGeometry.point2
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).comp
      (continuous_pi (by
        intro i
        fin_cases i <;> simp <;> fun_prop))
  exact hc.prodMk hv

/-- Similarity transport is continuous in lollipop coordinates. -/
theorem continuous_mapLollipop (S : PlaneSimilarity) :
    Continuous (fun L : Lollipop => S.mapLollipop L) := by
  rw [continuous_induced_rng]
  change Continuous (fun L : Lollipop =>
    ((S.mapLollipop L).center, (S.mapLollipop L).radial))
  have hc : Continuous (fun L : Lollipop => (S.mapLollipop L).center) := by
    change Continuous (fun L : Lollipop => S.toFun L.center)
    unfold PlaneSimilarity.toFun
    fun_prop
  have hr : Continuous (fun L : Lollipop => (S.mapLollipop L).radial) := by
    change Continuous (fun L : Lollipop => S.scale • S.orthogonal L.radial)
    fun_prop
  exact hc.prodMk hr

namespace DiagnosticBridge

/-- The displayed squared norm agrees with the primitive squared-distance
formula after lifting `R2` coordinates to `Point`. -/
theorem normSqPoint_toPoint_sub (x y : R2) :
    normSqPoint (R2.toPoint x - R2.toPoint y) =
      TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2 x y := by
  unfold normSqPoint dotPoint
    TheoremOneEndToEnd.PaulsenLinearAlgebra.distSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.normSq2
    TheoremOneEndToEnd.PaulsenLinearAlgebra.dot2
  simp

/-- Exact center-distance polynomial. -/
theorem centerDistanceSq_local (s t : ℝ) :
    centerDistanceSq (member s) (member t) = 18 * (t - s) ^ 2 := by
  unfold centerDistanceSq displacement normSqPoint dotPoint member
    PB.center TheoremOneManuscript.PrimitiveGeometry.point2
  simp
  ring

/-- Exact circle outer margin. -/
theorem outerMargin_local (s t : ℝ) :
    circleOuterMargin (member s) (member t) =
      (2 + s ^ 2 + t ^ 2) ^ 2 - 18 * (t - s) ^ 2 := by
  rw [circleOuterMargin, local_radius, local_radius,
    centerDistanceSq_local]
  unfold PB.radius
  ring

/-- Exact circle inner margin. -/
theorem innerMargin_local (s t : ℝ) :
    circleInnerMargin (member s) (member t) =
      18 * (t - s) ^ 2 - (t - s) ^ 2 * (s + t) ^ 2 := by
  rw [circleInnerMargin, local_radius, local_radius,
    centerDistanceSq_local]
  unfold PB.radius
  ring

/-- Forward anchor power is `F(s,t,1)`. -/
theorem forwardAnchorPower_local (s t : ℝ) :
    anchorPower (member s) (member t) = PB.F s t 1 := by
  rw [anchorPower, local_anchor, local_center, local_radius,
    normSqPoint_toPoint_sub]
  rw [show PB.anchor s =
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.stemPoint s 1 by
    simp [PB.anchor,
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.stemPoint]]
  exact (PB.F_eq_geometry s t 1).symm

/-- Reverse anchor power is `G(s,t,1)`. -/
theorem reverseAnchorPower_local (s t : ℝ) :
    anchorPower (member t) (member s) = PB.G s t 1 := by
  rw [anchorPower, local_anchor, local_center, local_radius,
    normSqPoint_toPoint_sub]
  rw [show PB.anchor t =
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.stemPoint t 1 by
    simp [PB.anchor,
      TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.stemPoint]]
  exact (PB.G_eq_geometry s t 1).symm

/-- Existing derivative diagnostic equals minus radius times `vertexAhead` for
the reverse mixed component. -/
theorem reverseDerivative_eq_neg_radius_mul_vertexAhead (s t : ℝ) :
    PB.GhalfDerivativeAtOne s t =
      -(PB.radius t) * vertexAhead (member t) (member s) := by
  unfold vertexAhead projectedCenterParameter displacement dotPoint
  rw [local_center, local_center, local_unitRadial, local_radius]
  unfold PB.GhalfDerivativeAtOne PB.radius PB.center PB.vector
    TheoremOneManuscript.PrimitiveGeometry.point2
  simp
  field_simp [ne_of_gt (PB.radius_pos t)]
  ring_nf

/-- Forward negative anchor power forces positive discriminant. -/
theorem forward_discriminant_pos_of_anchor_neg
    {s t : ℝ} (h : anchorPower (member s) (member t) < 0) :
    0 < lineDiscriminant (member s) (member t) := by
  have hid := PairChamberPort.anchorPower_eq_mixed_at_anchor
    (member s) (member t)
  nlinarith [sq_nonneg
    ((member s).radius - projectedCenterParameter (member s) (member t))]

/-- Determinant of actual unit directions. -/
theorem directionDet_local (s t : ℝ) :
    directionDet (member s) (member t) =
      (2 * (s - t) * (1 + s * t)) /
        (PB.radius s * PB.radius t) := by
  unfold directionDet detPoint
  rw [local_unitRadial, local_unitRadial]
  simp [PB.vector,
    TheoremOneManuscript.PrimitiveGeometry.point2]
  unfold PB.radius
  field_simp [ne_of_gt (PB.radius_pos s), ne_of_gt (PB.radius_pos t)]
  ring

/-- The line parameters are the old center-based parameters times radius. -/
theorem leftLineParameter_local {s t : ℝ}
    (hdet : 2 * (s - t) * (1 + s * t) ≠ 0) :
    leftLineParameter (member s) (member t) =
      PB.radius s * PB.lambda s t := by
  have hden : -(t * (1 - s ^ 2)) + s * (1 - t ^ 2) ≠ 0 := by
    intro h
    apply hdet
    have hfac :
        -(t * (1 - s ^ 2)) + s * (1 - t ^ 2) =
          (s - t) * (1 + s * t) := by ring
    have hprod : (s - t) * (1 + s * t) = 0 := by
      rw [← hfac]
      exact h
    calc
      2 * (s - t) * (1 + s * t) =
          2 * ((s - t) * (1 + s * t)) := by ring
      _ = 0 := by rw [hprod]; ring
  have hone : 1 + s * t ≠ 0 := by
    intro h
    apply hdet
    rw [h]
    ring
  have hone' : 1 + t * s ≠ 0 := by
    convert hone using 1 <;> ring
  unfold leftLineParameter displacement directionDet detPoint
  rw [local_center, local_center, local_unitRadial, local_unitRadial]
  simp [PB.center, PB.vector,
    TheoremOneManuscript.PrimitiveGeometry.point2]
  field_simp [ne_of_gt (PB.radius_pos s),
    ne_of_gt (PB.radius_pos t), hden, hone]
  simp [PB.lambda]
  field_simp [hone']
  ring_nf

/-- Symmetric line parameter formula. -/
theorem rightLineParameter_local {s t : ℝ}
    (hdet : 2 * (s - t) * (1 + s * t) ≠ 0) :
    rightLineParameter (member s) (member t) =
      PB.radius t * PB.mu s t := by
  have hden : -(t * (1 - s ^ 2)) + s * (1 - t ^ 2) ≠ 0 := by
    intro h
    apply hdet
    have hfac :
        -(t * (1 - s ^ 2)) + s * (1 - t ^ 2) =
          (s - t) * (1 + s * t) := by ring
    have hprod : (s - t) * (1 + s * t) = 0 := by
      rw [← hfac]
      exact h
    calc
      2 * (s - t) * (1 + s * t) =
          2 * ((s - t) * (1 + s * t)) := by ring
      _ = 0 := by rw [hprod]; ring
  have hone : 1 + s * t ≠ 0 := by
    intro h
    apply hdet
    rw [h]
    ring
  have hone' : 1 + t * s ≠ 0 := by
    convert hone using 1 <;> ring
  unfold rightLineParameter displacement directionDet detPoint
  rw [local_center, local_center, local_unitRadial, local_unitRadial]
  simp [PB.center, PB.vector,
    TheoremOneManuscript.PrimitiveGeometry.point2]
  field_simp [ne_of_gt (PB.radius_pos s),
    ne_of_gt (PB.radius_pos t), hden, hone]
  simp [PB.mu]
  field_simp [hone']
  ring_nf

end DiagnosticBridge

/-- Distinct ordered local members realize the strict four-crossing code. -/
theorem local_realizes_four
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    RealizesStrictPairCode StrictPairCode.four (member s) (member t) := by
  rcases PB.corrected_local_pair_data hs hst ht with
    ⟨hcircle, hFneg, _hFderiv, hGpos, hGderiv,
      hdet, hlambda, hmu⟩
  have hout : 0 < circleOuterMargin (member s) (member t) := by
    rw [DiagnosticBridge.outerMargin_local]
    exact sub_pos.mpr hcircle.2
  have hin : 0 < circleInnerMargin (member s) (member t) := by
    rw [DiagnosticBridge.innerMargin_local]
    exact sub_pos.mpr hcircle.1
  have hforwardPower : anchorPower (member s) (member t) < 0 := by
    rw [DiagnosticBridge.forwardAnchorPower_local]
    exact hFneg
  have hforwardDisc : 0 < lineDiscriminant (member s) (member t) :=
    DiagnosticBridge.forward_discriminant_pos_of_anchor_neg hforwardPower
  have hreversePower : 0 < anchorPower (member t) (member s) := by
    rw [DiagnosticBridge.reverseAnchorPower_local]
    exact hGpos
  have hreverseVertex : vertexAhead (member t) (member s) < 0 := by
    have hrpos := PB.radius_pos t
    rw [DiagnosticBridge.reverseDerivative_eq_neg_radius_mul_vertexAhead] at hGderiv
    nlinarith
  have hdet' : directionDet (member s) (member t) ≠ 0 := by
    rw [DiagnosticBridge.directionDet_local]
    exact div_ne_zero hdet
      (mul_ne_zero (PB.radius_pos s).ne' (PB.radius_pos t).ne')
  have hleft : (member s).radius <
      leftLineParameter (member s) (member t) := by
    rw [DiagnosticBridge.leftLineParameter_local hdet, local_radius]
    nlinarith [PB.radius_pos s]
  have hright : (member t).radius <
      rightLineParameter (member s) (member t) := by
    rw [DiagnosticBridge.rightLineParameter_local hdet, local_radius]
    nlinarith [PB.radius_pos t]
  exact ⟨hout, hin,
    ⟨hforwardDisc, hforwardPower⟩,
    Or.inr ⟨hreversePower, hreverseVertex⟩,
    by simpa [RayRayCodeRealized, StrictPairCode.four] using
      And.intro hdet' (And.intro hleft hright)⟩

/-- The corrected local family has exactly four finite crossings. -/
theorem local_pairCrossingCount_eq_four
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    pairCrossingCount (member s) (member t) = 4 := by
  simpa using pairCrossingCount_eq_of_realizes
    (local_realizes_four hs hst ht)

/-- The corrected local family is pairwise primitive-transverse. -/
theorem local_pair_transverse
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ (1 : ℝ) / 4) :
    PrimitivePairwiseTransverse (member s) (member t) :=
  primitivePairwiseTransverse_of_realizes (local_realizes_four hs hst ht)

/-- Same-cluster family based at an arbitrary base lollipop. -/
def around (Q : Lollipop) (t : ℝ) : Lollipop :=
  (similarityTo Q).mapLollipop (member t)

@[simp] theorem around_zero (Q : Lollipop) : around Q 0 = Q := by
  simp [around, similarityTo_standard]

/-- Continuity of the transported local family. -/
theorem continuous_around (Q : Lollipop) : Continuous (around Q) := by
  exact continuous_mapLollipop (similarityTo Q) |>.comp continuous_local

open Polynomial

/-- Only finitely many members of the local family pass through a given point:
membership in the circle is a quartic equation in the parameter with leading
coefficient `-1`, and membership in the stem forces a cubic equation with
leading coefficient `-3`. -/
theorem finite_member_through (x : Point) :
    {t : ℝ | x ∈ (member t).carrier}.Finite := by
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = 6 * (x 0 + x 1) := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e : ℝ, e = x 0 ^ 2 + x 1 ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ e : ℝ, e = x 1 + 6 := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ e : ℝ, e = 3 - 2 * x 0 := ⟨_, rfl⟩
  obtain ⟨f₀, hf₀⟩ : ∃ e : ℝ, e = x 1 := ⟨_, rfl⟩
  let p₁ : ℝ[X] := -X ^ 4 + C 16 * X ^ 2 - C e₁ * X + C e₀
  let p₂ : ℝ[X] := -C 3 * X ^ 3 + C f₂ * X ^ 2 + C f₁ * X - C f₀
  have hp₁ : p₁ ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 4) h
    simp [p₁, coeff_X_pow, coeff_C_mul] at this
  have hp₂ : p₂ ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 3) h
    simp [p₂, coeff_X_pow, coeff_C_mul] at this
  refine ((Polynomial.finite_setOf_isRoot hp₁).union
    (Polynomial.finite_setOf_isRoot hp₂)).subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq, Set.mem_union, IsRoot.def] at ht ⊢
  have hc0 : (member t).center 0 = 3 * t := by
    simp [member, PB.center, R2.toPoint, TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.center,
      TheoremOneManuscript.PrimitiveGeometry.point2]
  have hc1 : (member t).center 1 = 3 * t := by
    simp [member, PB.center, R2.toPoint, TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.center,
      TheoremOneManuscript.PrimitiveGeometry.point2]
  have hv0 : (member t).radial 0 = 1 - t ^ 2 := by
    simp [member, PB.vector, R2.toPoint, TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.vector,
      TheoremOneManuscript.PrimitiveGeometry.point2]
  have hv1 : (member t).radial 1 = -2 * t := by
    simp [member, PB.vector, R2.toPoint, TheoremOneManuscript.PrimitiveGeometry.PolynomialBlowUp.vector,
      TheoremOneManuscript.PrimitiveGeometry.point2]
  rcases ht with hcirc | ⟨s, -, hs⟩
  · left
    have hr : (member t).radius = 1 + t ^ 2 := by
      rw [local_radius]; rfl
    have hsq : ‖x - (member t).center‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
      rw [show ‖x - (member t).center‖ = (member t).radius from hcirc, hr]
    rw [point_norm_sq_eq] at hsq
    simp only [PiLp.sub_apply, hc0, hc1] at hsq
    simp only [p₁, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg]
    rw [he₁, he₀]
    nlinarith [hsq]
  · right
    have h0 : x 0 = 3 * t + s * (1 - t ^ 2) := by
      rw [← hc0, ← hv0, hs]; simp
    have h1 : x 1 = 3 * t + s * (-2 * t) := by
      rw [← hc1, ← hv1, hs]; simp
    simp only [p₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg]
    rw [hf₂, hf₁, hf₀, h0, h1]
    ring

/-- The same finiteness for the family transported to a base lollipop. -/
theorem finite_around_through (Q : Lollipop) (x : Point) :
    {t : ℝ | x ∈ (around Q t).carrier}.Finite := by
  refine (finite_member_through ((similarityTo Q).invFun x)).subset ?_
  intro t ht
  have h := (PlaneSimilarity.mem_map_carrier_iff (similarityTo Q) (member t)
    ((similarityTo Q).invFun x)).1
  rw [PlaneSimilarity.right_inv] at h
  exact h ht

end PolynomialFamily
end Lower
end EndToEnd
end Concrete
end Lollipop

/-!
Manuscript Lemma 8.3 (`lem:local4`): the polynomial family starts at the
standard unit lollipop and every two ordered members in `[0, 1/4]` have four
transverse crossings, none at an anchor.
-/

namespace Lollipop.Manuscript.Lemma_8_3

open Concrete Concrete.EndToEnd Concrete.EndToEnd.Lower

def CoreStatement : Prop :=
  Continuous PolynomialFamily.member /\
  PolynomialFamily.member 0 = standardLollipop /\
  (forall {s t : Real}, 0 <= s -> s < t -> t <= (1 : Real) / 4 ->
    pairCrossingCount (PolynomialFamily.member s) (PolynomialFamily.member t) = 4 /\
    PrimitivePairwiseTransverse
      (PolynomialFamily.member s) (PolynomialFamily.member t) /\
    (PolynomialFamily.member s).anchor ∉
      pairCrossingSet (PolynomialFamily.member s) (PolynomialFamily.member t) /\
    (PolynomialFamily.member t).anchor ∉
      pairCrossingSet (PolynomialFamily.member s) (PolynomialFamily.member t))

end Lollipop.Manuscript.Lemma_8_3

namespace Lollipop.Manuscript.Lemma_8_3

open Concrete Concrete.EndToEnd Concrete.EndToEnd.Lower

theorem proof : CoreStatement := by
  refine ⟨PolynomialFamily.continuous_local, PolynomialFamily.local_zero, ?_⟩
  intro s t hs hst ht
  exact ⟨PolynomialFamily.local_pairCrossingCount_eq_four hs hst ht,
    PolynomialFamily.local_pair_transverse hs hst ht,
    left_anchor_not_mem_pairCrossingSet_of_realizes
      (PolynomialFamily.local_realizes_four hs hst ht),
    right_anchor_not_mem_pairCrossingSet_of_realizes
      (PolynomialFamily.local_realizes_four hs hst ht)⟩

end Lollipop.Manuscript.Lemma_8_3
