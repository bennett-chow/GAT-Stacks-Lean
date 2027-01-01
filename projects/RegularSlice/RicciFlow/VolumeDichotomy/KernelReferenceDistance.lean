/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.KernelCenterDistance
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient

/-! Actual two-kernel distance comparison. Positive kernel chart masses and
center moments give first transport costs; native kernel contraction then
bounds the distance between the two actual earlier-slice representatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory Metric ProbabilityTheory
open MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A second distance moment about one center gives first-moment integrability
about every actual point. -/
theorem integrable_dist_of_integrable_center_dist_sq
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x z : X)
    (hi : Integrable (fun y => (dist z y) ^ 2) μ) : Integrable (fun y => dist x y) μ := by
  have hz : Integrable (fun y => dist z y) μ := by
    apply ((integrable_const (1 : ℝ)).add hi).mono'
      ((continuous_const.dist continuous_id).aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    change dist z y ≤ 1 + (dist z y) ^ 2
    nlinarith [sq_nonneg (dist z y - 1)]
  apply ((integrable_const (dist x z)).add hz).mono'
    ((continuous_const.dist continuous_id).aestronglyMeasurable)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle x z y

/-- The primary primal transport from an actual point mass is bounded by its
real first moment, with no separate transport inequality assumed. -/
theorem wassersteinOnePrimal_dirac_le_of_first_moment
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x : X)
    (hi : Integrable (fun y => dist x y) (μ : Measure X)) {B : ℝ}
    (hB : (∫ y, dist x y ∂(μ : Measure X)) ≤ B) :
    wassersteinOnePrimal ((Measure.dirac x).toProbabilityMeasure) μ ≤ ENNReal.ofReal B := by
  rw [wassersteinOnePrimal_dirac]
  simp only [edist_dist]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => dist_nonneg))]
  exact ENNReal.ofReal_le_ofReal hB

/-- A metric-space transport triangle with two actual first moment bounds. -/
theorem edist_le_of_two_first_moment_bounds
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    (μ ν : ProbabilityMeasure X) (x y : X) {Bx By : ℝ}
    {D : ℝ≥0∞}
    (hix : Integrable (fun z => dist x z) (μ : Measure X))
    (hiy : Integrable (fun z => dist y z) (ν : Measure X))
    (hBx : (∫ z, dist x z ∂(μ : Measure X)) ≤ Bx)
    (hBy : (∫ z, dist y z ∂(ν : Measure X)) ≤ By)
    (hμν : wassersteinOnePrimal μ ν ≤ D) :
    edist x y ≤ ENNReal.ofReal Bx + D + ENNReal.ofReal By := by
  have hx := wassersteinOnePrimal_dirac_le_of_first_moment μ x hix hBx
  have hy := wassersteinOnePrimal_dirac_le_of_first_moment ν y hiy hBy
  have hy' : wassersteinOnePrimal ν (Measure.dirac y).toProbabilityMeasure ≤ ENNReal.ofReal By := by
    rw [wassersteinOnePrimal_comm]
    exact hy
  calc
    edist x y = wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (Measure.dirac y).toProbabilityMeasure :=
      (wassersteinOnePrimal_dirac_dirac_of_borel x y).symm
    _ ≤ wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure μ +
        (wassersteinOnePrimal μ ν +
          wassersteinOnePrimal ν (Measure.dirac y).toProbabilityMeasure) :=
      (wassersteinOnePrimal_triangle _ _ _).trans
        (add_le_add le_rfl
          (wassersteinOnePrimal_triangle μ ν (Measure.dirac y).toProbabilityMeasure))
    _ ≤ ENNReal.ofReal Bx + (D + ENNReal.ofReal By) := add_le_add hx (add_le_add hμν hy')
    _ = _ := (add_assoc _ _ _).symm

/-- Actual backward-kernel contraction and the primal triangle inequality
bound earlier-slice point distances by their two first transport moments and
the original terminal point distance. -/
theorem kernel_reference_edist_le_of_first_moments
    {I : Set ℝ} (F : Bamler.MetricFlow I) (s t : I) (hst : s ≤ t)
    (p q : F.Slice t) (x y : F.Slice s) {Bx By : ℝ}
    (hix : Integrable (fun z => dist x z) (F.kernel s t hst p))
    (hiy : Integrable (fun z => dist y z) (F.kernel s t hst q))
    (hBx : (∫ z, dist x z ∂F.kernel s t hst p) ≤ Bx)
    (hBy : (∫ z, dist y z ∂F.kernel s t hst q) ≤ By) :
    edist x y ≤ ENNReal.ofReal Bx + edist p q + ENNReal.ofReal By := by
  exact edist_le_of_two_first_moment_bounds
    (F.kernelProbability s t hst p) (F.kernelProbability s t hst q) x y
    hix hiy hBx hBy (F.wassersteinOnePrimal_kernel_le_edist s t hst p q)

/-- Kernel chart masses and genuine H-center-type second moment bounds give
the actual reference-point distance estimate on the same earlier slice. -/
theorem kernel_reference_edist_le_of_mass_and_second_moments
    {I : Set ℝ} (F : Bamler.MetricFlow I) (s t : I) (hst : s ≤ t)
    (p q : F.Slice t) (x y cx cy : F.Slice s) {rx ry bx b_y Vx Vy : ℝ}
    (hbx : 0 < bx) (hby : 0 < b_y)
    (hmx : bx ≤ (F.kernel s t hst p).real (ball x rx))
    (hmy : b_y ≤ (F.kernel s t hst q).real (ball y ry))
    (hix : Integrable (fun z => (dist cx z) ^ 2) (F.kernel s t hst p))
    (hiy : Integrable (fun z => (dist cy z) ^ 2) (F.kernel s t hst q))
    (hVx : (∫ z, (dist cx z) ^ 2 ∂F.kernel s t hst p) ≤ Vx)
    (hVy : (∫ z, (dist cy z) ^ 2 ∂F.kernel s t hst q) ≤ Vy) :
    edist x y ≤ ENNReal.ofReal (rx + Real.sqrt (Vx / bx) + Real.sqrt Vx) + edist p q +
      ENNReal.ofReal (ry + Real.sqrt (Vy / b_y) + Real.sqrt Vy) := by
  apply kernel_reference_edist_le_of_first_moments F s t hst p q x y
  · exact integrable_dist_of_integrable_center_dist_sq _ x cx hix
  · exact integrable_dist_of_integrable_center_dist_sq _ y cy hiy
  · exact kernel_center_first_transport_moment_le _ x cx hbx hmx hix hVx
  · exact kernel_center_first_transport_moment_le _ y cy hby hmy hiy hVy

end RicciFlow.VolumeDichotomy
