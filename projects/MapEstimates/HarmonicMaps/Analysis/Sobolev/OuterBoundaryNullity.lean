/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ClassicalMonotonicity
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# No outer boundary mass for an actual stationary energy limit

The input is weak
convergence of the actual finite energy measures on a fixed open ball, not only
vague convergence of tests compactly supported in that ball. The finite target
dimension may vary. Actual radial energy tends to zero; no sphere-nullity,
energy-measure homogeneity, or uniform energy budget is assumed.

A bounded continuous ramp detects the whole complement of the open outer ball.
The existing classical shell estimate controls its integral. Weak convergence
also gives total-energy convergence, so the shell estimate passes directly to
its exact limiting mass without first extracting a uniform upper bound.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private def outerRampValue (a : E) (s R : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((‖x - a‖ - s) / (R - s)))

private theorem outerRampValue_bounds (a : E) (s R : ℝ) (x : E) :
    0 ≤ outerRampValue a s R x ∧ outerRampValue a s R x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private def outerRamp (a : E) (s R : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨outerRampValue a s R, by
      change Continuous (fun x : E => max 0 (min 1 ((‖x - a‖ - s) / (R - s))))
      fun_prop⟩ 1 (by
      intro x y
      change dist (outerRampValue a s R x) (outerRampValue a s R y) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [
        (outerRampValue_bounds a s R x).1, (outerRampValue_bounds a s R x).2,
        (outerRampValue_bounds a s R y).1, (outerRampValue_bounds a s R y).2])

private theorem outerRamp_zero {a : E} {s R : ℝ} (hsR : s < R)
    {x : E} (hx : ‖x - a‖ ≤ s) : outerRamp a s R x = 0 := by
  have hq : (‖x - a‖ - s) / (R - s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hsR).le
  change max 0 (min 1 ((‖x - a‖ - s) / (R - s))) = 0
  rw [min_eq_right (hq.trans (by norm_num)), max_eq_left hq]

private theorem outerRamp_one {a : E} {s R : ℝ} (hsR : s < R)
    {x : E} (hx : R ≤ ‖x - a‖) : outerRamp a s R x = 1 := by
  have hq : 1 ≤ (‖x - a‖ - s) / (R - s) := by
    apply (le_div_iff₀ (sub_pos.mpr hsR)).mpr
    linarith only [hx]
  change max 0 (min 1 ((‖x - a‖ - s) / (R - s))) = 1
  rw [min_eq_left hq, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

private theorem integral_outerRamp_energy_le_shell
    {n : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {a : E} {R s : ℝ}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)) (hsR : s < R) :
    (∫ x in ball a R, weakEnergyDensity hu x * outerRamp a s R x) ≤
      ∫ x in ball a R \ ball a s, weakEnergyDensity hu x := by
  have hprod : IntegrableOn
      (fun x => weakEnergyDensity hu x * outerRamp a s R x) (ball a R) :=
    (integrable_weakEnergyDensity hu).mul_continuousOn_of_subset
      (outerRamp a s R).continuous.continuousOn measurableSet_ball
      (isCompact_closedBall a R) ball_subset_closedBall
  have hind : IntegrableOn
      ((ball a s)ᶜ.indicator (weakEnergyDensity hu)) (ball a R) :=
    (integrable_weakEnergyDensity hu).indicator measurableSet_ball.compl
  have hi : (∫ x in ball a R, weakEnergyDensity hu x * outerRamp a s R x) ≤
      ∫ x in ball a R, (ball a s)ᶜ.indicator (weakEnergyDensity hu) x := by
    apply integral_mono_ae hprod hind
    apply Eventually.of_forall
    intro x
    change weakEnergyDensity hu x * outerRamp a s R x ≤ _
    by_cases hx : x ∈ ball a s
    · have hn : ‖x - a‖ ≤ s := by
        exact (show ‖x - a‖ < s by simpa only [mem_ball, dist_eq_norm] using hx).le
      rw [outerRamp_zero hsR hn, mul_zero,
        Set.indicator_of_notMem (show x ∉ (ball a s)ᶜ from fun h => h hx)]
    · rw [Set.indicator_of_mem (show x ∈ (ball a s)ᶜ from hx)]
      exact mul_le_of_le_one_right (weakEnergyDensity_nonneg hu x)
        (outerRampValue_bounds a s R x).2
  change _ ≤ ∫ x in ball a R ∩ (ball a s)ᶜ, weakEnergyDensity hu x
  simpa only [setIntegral_indicator measurableSet_ball.compl] using hi

/-- Actual finite energy measures cannot acquire mass on or beyond the outer
sphere when stationarity holds on the source ball and actual radial energy
vanishes. The finite target dimension may vary with the sequence index. -/
theorem measure_compl_ball_eq_zero_of_tendsto_weakEnergyMeasure
    {a : E} {R : ℝ} (hR : 0 < R)
    {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (ball a R))
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (hrad : Tendsto (fun i => ∫ x in ball a R,
      ‖weakDifferential (hus i) x (x - a)‖ ^ 2) atTop (𝓝 0)) :
    (μ : Measure E) (ball a R)ᶜ = 0 := by
  have htest (f : E →ᵇ ℝ) :
      Tendsto (fun i => ∫ x in ball a R, weakEnergyDensity (hus i) x * f x)
        atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    simpa only [integral_weakEnergyMeasure] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hmass : Tendsto (fun i => ∫ x in ball a R, weakEnergyDensity (hus i) x)
      atTop (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one,
      integral_const, smul_eq_mul] using htest 1
  have hbound (s : ℝ) (hs0 : 0 < s) (hsR : s < R) :
      (μ : Measure E) (ball a R)ᶜ ≤ ENNReal.ofReal
        (max (1 - (s / R) ^ ((d : ℝ) - 2)) 0 * (μ : Measure E).real univ) := by
    let A : ℝ := max (1 - (s / R) ^ ((d : ℝ) - 2)) 0
    have hi (i : ℕ) :
        (∫ x in ball a R, weakEnergyDensity (hus i) x * outerRamp a s R x) ≤
          A * (∫ x in ball a R, weakEnergyDensity (hus i) x) +
            2 * s ^ (-2 : ℝ) *
              ∫ x in ball a R, ‖weakDifferential (hus i) x (x - a)‖ ^ 2 :=
      (integral_outerRamp_energy_le_shell (hus i) hsR).trans
        ((hs i).integral_energy_annulus_le_radial_error measurableSet_ball a
          hs0 hsR.le (Subset.refl _))
    have hl : Tendsto
        (fun i => A * (∫ x in ball a R, weakEnergyDensity (hus i) x) +
          2 * s ^ (-2 : ℝ) *
            ∫ x in ball a R, ‖weakDifferential (hus i) x (x - a)‖ ^ 2)
        atTop (𝓝 (A * (μ : Measure E).real univ)) := by
      simpa only [mul_zero, add_zero] using
        (hmass.const_mul A).add (hrad.const_mul (2 * s ^ (-2 : ℝ)))
    have hlimbound : (∫ x, outerRamp a s R x ∂(μ : Measure E)) ≤
        A * (μ : Measure E).real univ :=
      le_of_tendsto_of_tendsto (htest (outerRamp a s R)) hl (Eventually.of_forall hi)
    have hm : (μ : Measure E) (ball a R)ᶜ ≤
        ENNReal.ofReal (∫ x, outerRamp a s R x ∂(μ : Measure E)) := by
      apply ((outerRamp a s R).integrable (μ : Measure E)).measure_le_integral
        (Eventually.of_forall fun x => (outerRampValue_bounds a s R x).1)
      intro x hx
      have hn : R ≤ ‖x - a‖ := by
        simpa only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hx
      rw [outerRamp_one hsR hn]
    exact hm.trans (ENNReal.ofReal_le_ofReal hlimbound)
  have hc : ContinuousAt
      (fun s : ℝ => max (1 - (s / R) ^ ((d : ℝ) - 2)) 0 *
        (μ : Measure E).real univ) R := by
    have hp : ContinuousAt (fun s : ℝ => (s / R) ^ ((d : ℝ) - 2)) R :=
      (continuousAt_id.div_const R).rpow_const
        (Or.inl (by
          simpa only [id_eq, div_self hR.ne'] using (one_ne_zero : (1 : ℝ) ≠ 0)))
    exact ((continuousAt_const.sub hp).max continuousAt_const).mul continuousAt_const
  have hlim : Tendsto
      (fun s : ℝ => ENNReal.ofReal
        (max (1 - (s / R) ^ ((d : ℝ) - 2)) 0 * (μ : Measure E).real univ))
      (𝓝[<] R) (𝓝 0) := by
    have hh := (ENNReal.continuous_ofReal.continuousAt.comp hc).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio R))
    simpa only [Function.comp_def, div_self hR.ne', Real.one_rpow, sub_self, max_self,
      zero_mul, ENNReal.ofReal_zero] using hh
  apply le_antisymm ?_ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Ioo_mem_nhdsLT hR] with s hsR
  exact hbound s hsR.1 hsR.2

/-- In particular the actual weak energy limit gives no mass to the outer
sphere. This is deduced from actual shell control, not assumed as a continuity
set condition for weak convergence. -/
theorem measure_sphere_eq_zero_of_tendsto_weakEnergyMeasure
    {a : E} {R : ℝ} (hR : 0 < R)
    {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (ball a R))
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (hrad : Tendsto (fun i => ∫ x in ball a R,
      ‖weakDifferential (hus i) x (x - a)‖ ^ 2) atTop (𝓝 0)) :
    (μ : Measure E) (sphere a R) = 0 := by
  apply measure_mono_null ?_
    (measure_compl_ball_eq_zero_of_tendsto_weakEnergyMeasure hR hus hs hμ hrad)
  intro x hx
  change ¬dist x a < R
  rw [mem_sphere] at hx
  exact not_lt_of_ge hx.ge

end DeGiorgi
