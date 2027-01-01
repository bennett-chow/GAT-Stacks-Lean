/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeightedEnergy
import HarmonicMaps.MeasureTheory.BallIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy

/-!
# Classical scale-invariant Dirichlet energy

Smooth decreasing profiles converge to the open-ball indicator. Dominated
convergence passes weighted monotonicity to the actual classical energy.
Restriction to the radius ball removes any boundedness assumption on the domain.

Source: Chow--Jiang--Naber, `Chapter4.tex`,
`e:stationary:classical_normalized_energy`, the monotonicity conclusion of
`t:monotonicity`, and `cor: 4.3 01112025`(1), snapshot `received-2026-10-23`.
The exact annular identity and representative-level rigidity are separate results.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace DeGiorgi

private def classicalCutoff (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 2 - ε - t) / ε)

private theorem contDiff_classicalCutoff (ε : ℝ) :
    ContDiff ℝ ∞ (classicalCutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

private theorem classicalCutoff_support {ε : ℝ} (hε : 0 < ε) :
    tsupport (classicalCutoff ε) ⊆ Iio (1 / 2 : ℝ) := by
  have hs : tsupport (classicalCutoff ε) ⊆ Iic (1 / 2 - ε) := by
    apply closure_minimal _ isClosed_Iic
    intro t ht
    change t ≤ 1 / 2 - ε
    apply le_of_not_gt
    intro hh
    apply ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  intro t ht
  have hh := hs ht
  change t ≤ 1 / 2 - ε at hh
  change t < 1 / 2
  linarith

private theorem classicalCutoff_antitone {ε : ℝ} (hε : 0 < ε) :
    Antitone (classicalCutoff ε) := by
  intro s t hst
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hε.le)

private theorem tendsto_classicalCutoff_one {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) {t : ℝ}
    (ht : t < 1 / 2) : Tendsto (fun j => classicalCutoff (ε j) t) atTop (𝓝 1) := by
  have he : ∀ᶠ j in atTop, ε j < (1 / 2 - t) / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with j hj
  symm
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (hε j)).mpr
  linarith

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The classical scale-invariant Dirichlet energy on the open ball, without a factor `1/2`. -/
def scaledDirichletEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) (r : ℝ) : ℝ :=
  r ^ (2 - (d : ℝ)) * ∫ x in Metric.ball a r, weakEnergyDensity hu x

/-- Classical energy is nonnegative at every nonnegative radius. -/
theorem scaledDirichletEnergy_nonneg
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (a : E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scaledDirichletEnergy hu a r :=
  mul_nonneg (Real.rpow_nonneg hr _) (integral_nonneg (weakEnergyDensity_nonneg hu))

/-- Classical energy is continuous on every admissible positive-radius interval. -/
theorem continuousOn_scaledDirichletEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (a : E) {R : ℝ}
    (hball : Metric.ball a R ⊆ Ω) :
    ContinuousOn (scaledDirichletEnergy hu a) (Ioc 0 R) := by
  have hc : ContinuousOn (fun r : ℝ => ∫ x in Metric.ball a r,
      weakEnergyDensity hu x ∂volume.restrict Ω) (Ioc 0 R) := by
    intro r hr
    apply ((integrable_weakEnergyDensity hu).continuousAt_integral_ball a ?_).continuousWithinAt
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
    exact measure_mono_null inter_subset_left
      (Measure.addHaar_sphere_of_ne_zero volume a hr.1.ne')
  have hp : ContinuousOn (fun r : ℝ => r ^ (2 - (d : ℝ))) (Ioc 0 R) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl hr.1.ne')
  apply (hp.mul hc).congr
  intro r hr
  dsimp only [scaledDirichletEnergy, Pi.mul_apply]
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr ((Metric.ball_subset_ball hr.2).trans hball)]

/-- Classical energy is unchanged by a.e. equality of genuine Sobolev maps. -/
theorem scaledDirichletEnergy_congr (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (a : E) {r : ℝ} (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r = scaledDirichletEnergy hv a r := by
  unfold scaledDirichletEnergy
  congr 1
  exact integral_congr_ae ((weakEnergyDensity_ae_eq hΩ hu hv huv).filter_mono
    (ae_mono (Measure.restrict_mono hball le_rfl)))

private theorem tendsto_weightedDirichletEnergy_classicalCutoff
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (hΩ : MeasurableSet Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => weightedDirichletEnergy hu (classicalCutoff (ε j)) a r) atTop
      (𝓝 (scaledDirichletEnergy hu a r)) := by
  have he := (integrable_weakEnergyDensity hu).mono_set hball
  have hq : Continuous (fun x : E => ‖x - a‖ ^ 2 / (2 * r ^ 2)) := by fun_prop
  have hi : Tendsto (fun j => ∫ x in Metric.ball a r,
      weakEnergyDensity hu x * classicalCutoff (ε j) (‖x - a‖ ^ 2 / (2 * r ^ 2))) atTop
      (𝓝 (∫ x in Metric.ball a r, weakEnergyDensity hu x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖weakEnergyDensity hu x‖)
      (fun j => he.aestronglyMeasurable.mul
        (((contDiff_classicalCutoff (ε j)).continuous.comp hq).aestronglyMeasurable)) he.norm
    · intro j
      exact Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul, classicalCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' : ‖x - a‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
      have ht : ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 := by
        apply (div_lt_iff₀ (by positivity : 0 < 2 * r ^ 2)).mpr
        nlinarith [norm_nonneg (x - a)]
      simpa only [mul_one, Pi.mul_apply, Function.comp_apply] using
        tendsto_const_nhds.mul (tendsto_classicalCutoff_one hε hlim ht)
  simp_rw [weightedDirichletEnergy_eq_integral_ball hu hΩ
    (classicalCutoff_support (hε _)) a hr hball]
  exact hi.const_mul _

private theorem IsDomainStationary.monotoneOn_scaledDirichletEnergy_of_bounded
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    MonotoneOn (scaledDirichletEnergy hu a) (Ioc 0 R) := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  intro s hs r hr hsr
  apply le_of_tendsto_of_tendsto
    (tendsto_weightedDirichletEnergy_classicalCutoff hu hΩ a hs.1
      ((Metric.ball_subset_ball hs.2).trans hball) hε hlim)
    (tendsto_weightedDirichletEnergy_classicalCutoff hu hΩ a hr.1
      ((Metric.ball_subset_ball hr.2).trans hball) hε hlim)
  exact Eventually.of_forall fun j => h.monotoneOn_weightedDirichletEnergy hΩ hΩb
    (contDiff_classicalCutoff (ε j)) (classicalCutoff_support (hε j))
    (fun _ _ => (classicalCutoff_antitone (hε j)).deriv_nonpos) a hball hs hr hsr

/-- Weak domain stationarity gives monotone classical energy on every admissible radius interval. -/
theorem IsDomainStationary.monotoneOn_scaledDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    MonotoneOn (scaledDirichletEnergy hu a) (Ioc 0 R) := by
  have hh := (h.restrict hΩ Metric.isOpen_ball hball).monotoneOn_scaledDirichletEnergy_of_bounded
    measurableSet_ball Metric.isBounded_ball a (Subset.refl _)
  intro s hs r hr hsr
  simpa only [scaledDirichletEnergy, weakEnergyDensity_restrict] using hh hs hr hsr

/-- Unit-scale energy controls all smaller admissible scales, with no dimensional factor. -/
theorem IsDomainStationary.scaledDirichletEnergy_le_total_energy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a : E) (hball : Metric.ball a 1 ⊆ Ω)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    scaledDirichletEnergy hu a r ≤ ∫ x in Ω, weakEnergyDensity hu x := by
  have hh := h.monotoneOn_scaledDirichletEnergy hΩ a hball ⟨hr, hr1⟩
    ⟨by norm_num, le_rfl⟩ hr1
  have hi := setIntegral_mono_set (integrable_weakEnergyDensity hu)
    (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall hball)
  simp only [scaledDirichletEnergy, Real.one_rpow, one_mul] at hh
  exact hh.trans hi

/-- The scaled radial square is bounded by the classical energy on the same ball. -/
theorem scaled_radial_integral_le_scaledDirichletEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    r ^ (-(d : ℝ)) * (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      scaledDirichletEnergy hu a r := by
  have hK : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2)
      (Metric.ball a r) := by
    have hh := (memLp_weakDifferential_apply_sub
      (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j))
      Metric.isBounded_ball a).norm.integrable_sq
    simpa only [IntegrableOn, weakDifferential_restrict] using hh
  have hI := (integrable_weakEnergyDensity hu).mono_set hball
  have hle : (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      r ^ 2 * ∫ x in Metric.ball a r, weakEnergyDensity hu x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hK (hI.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x - a‖ ≤ r := (Metric.mem_ball.mp hx).le
    calc
      ‖weakDifferential hu x (x - a)‖ ^ 2 ≤ weakEnergyDensity hu x * ‖x - a‖ ^ 2 :=
        norm_weakDifferential_apply_sq_le hu x (x - a)
      _ ≤ weakEnergyDensity hu x * r ^ 2 := by
        gcongr
        · exact weakEnergyDensity_nonneg hu x
      _ = _ := by ring
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  unfold scaledDirichletEnergy
  rw [hp]
  convert mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le (-(d : ℝ))) using 1; ring

section
open Metric

/-- The regularized cutoff is bounded above by the classical ball energy. -/
theorem regularizedDirichletEnergy_le_scaledDirichletEnergy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩ : MeasurableSet Ω) (a : E) {r : ℝ} (hr : 0 < r)
    (hb : ball a r ⊆ Ω) :
    regularizedDirichletEnergy hu a r ≤ scaledDirichletEnergy hu a r := by
  rw [regularizedDirichletEnergy_eq_integral_ball hu hΩ a hr hb, scaledDirichletEnergy]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  refine integral_mono_of_nonneg ?_ ((integrable_weakEnergyDensity hu).mono_set hb) ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with x hx
    have hx' : ‖x - a‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
    apply mul_nonneg _ (weakEnergyDensity_nonneg hu x)
    have hh : ‖x - a‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx'.le 2
    have hd : ‖x - a‖ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr hh
    linarith only [hd]
  · filter_upwards with x
    exact mul_le_of_le_one_left (weakEnergyDensity_nonneg hu x)
      (by have := div_nonneg (sq_nonneg ‖x - a‖) (sq_nonneg r); linarith)

end

end DeGiorgi
