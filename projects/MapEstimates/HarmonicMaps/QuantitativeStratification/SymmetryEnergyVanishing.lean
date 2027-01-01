/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.TangentialEnergyPlaneContinuity

/-!
# Vanishing symmetry scores and actual inner tangential energy

Small actual scores for converging planes give vanishing fixed-plane energy
on the same ball. Sources and target dimensions may vary. An eventual local
energy bound suffices. The older finite-measure endpoint is a specialization;
no stationarity or tangential weak limit is assumed.

Source: Chow--Jiang--Naber, Chapter4 symmetry transfer,
`t:symmetry_transfer:whole_ball`, working book v55. The canonical score summand
in Symmetry is shared with center transfer and anchored energy estimates.
-/

open MeasureTheory Filter Set Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem integral_tangential_le_add_projection_gap
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hball : ball a r ⊆ Ω) :
    (∫ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
      (∫ y in ball a r, weakTangentialEnergyDensity hu Q y) +
        ‖P.starProjection - Q.starProjection‖ *
          ∫ y in ball a r, weakEnergyDensity hu y := by
  have hiP := (integrable_weakTangentialEnergyDensity hu P).mono_set hball
  have hiQ := (integrable_weakTangentialEnergyDensity hu Q).mono_set hball
  have hiE := (integrable_weakEnergyDensity hu).mono_set hball
  calc
    _ ≤ ∫ y in ball a r, weakTangentialEnergyDensity hu Q y +
        ‖P.starProjection - Q.starProjection‖ * weakEnergyDensity hu y := by
      apply integral_mono_ae hiP (hiQ.add (hiE.const_mul _))
      apply Eventually.of_forall
      intro y
      have h := (le_abs_self (weakTangentialEnergyDensity hu P y -
        weakTangentialEnergyDensity hu Q y)).trans
          (abs_weakTangentialEnergyDensity_sub_le hu P Q y)
      change weakTangentialEnergyDensity hu P y ≤
        weakTangentialEnergyDensity hu Q y + _
      linarith only [h]
    _ = _ := by rw [integral_add hiQ (hiE.const_mul _), integral_const_mul]

/-- An eventual local energy bound allows converging selected planes to be
replaced by their limit in vanishing actual symmetry scores. Source domains
and finite target dimensions may vary with the sequence. -/
theorem tendsto_integral_tangential_zero_of_local_energy_bound
    {d : ℕ} {targetDim : ℕ → ℕ}
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (Ω i))
    (Ps : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hP : Tendsto (fun i => (Ps i).starProjection) atTop (𝓝 P.starProjection))
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : ∀ᶠ i in atTop, ball a r ⊆ Ω i)
    {B : ℝ} (henergy : ∀ᶠ i in atTop,
      (∫ y in ball a r, weakEnergyDensity (hus i) y) ≤ B)
    (hscore : Tendsto (fun i => weakSymmetryEnergy (hus i) (Ps i) a r)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y in ball a r, weakTangentialEnergyDensity (hus i) P y)
      atTop (𝓝 0) := by
  have hmoving : Tendsto
      (fun i => ∫ y in ball a r, weakTangentialEnergyDensity (hus i) (Ps i) y)
      atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun i =>
        integral_nonneg (weakTangentialEnergyDensity_nonneg (hus i) (Ps i)))
    · filter_upwards [hball] with i hi
      exact integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy
        (hus i) (Ps i) a hr hi
    · simpa only [mul_zero] using
        hscore.const_mul (volume.real (ball a r) / r ^ 2)
  have hgap : Tendsto (fun i => ‖P.starProjection - (Ps i).starProjection‖)
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => P.starProjection) atTop
        (𝓝 P.starProjection) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hc.sub hP).norm
  have hupper : ∀ᶠ i in atTop,
      (∫ y in ball a r, weakTangentialEnergyDensity (hus i) P y) ≤
        (∫ y in ball a r, weakTangentialEnergyDensity (hus i) (Ps i) y) +
          ‖P.starProjection - (Ps i).starProjection‖ * B := by
    filter_upwards [hball, henergy] with i hi he
    exact (integral_tangential_le_add_projection_gap (hus i) P (Ps i) a hi).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  apply squeeze_zero'
    (Eventually.of_forall fun i =>
      integral_nonneg (weakTangentialEnergyDensity_nonneg (hus i) P)) hupper
  simpa only [zero_mul, add_zero] using hmoving.add (hgap.mul_const B)

/-- Small actual symmetry scores for convergent planes force the inner energy
of the limiting plane to vanish. The source and ball are fixed; targets vary.
Total finite-measure convergence supplies all mass control. No stationarity,
limiting map, or tangential-measure convergence is required. -/
theorem tendsto_integral_tangential_energy_zero_of_symmetryEnergy_tendsto_zero
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (Ps : ℕ → Submodule ℝ E) (P : Submodule ℝ E)
    (hP : Tendsto (fun i => (Ps i).starProjection) atTop (𝓝 P.starProjection))
    (a : E) {r : ℝ} (hr : 0 < r) (hball : ball a r ⊆ Ω)
    (hscore : Tendsto (fun i => weakSymmetryEnergy (hus i) (Ps i) a r)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y in ball a r, weakTangentialEnergyDensity (hus i) P y)
      atTop (𝓝 0) := by
  have he : Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y) atTop
      (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [integral_weakEnergyMeasure, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one, integral_const, smul_eq_mul, weakEnergyMeasure_real_univ] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (1 : E →ᵇ ℝ)
  have hb : ∀ᶠ i in atTop,
      (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ (μ : Measure E).real univ + 1 :=
    ((tendsto_order.mp he).2 _ (lt_add_one _)).mono fun _ hi => hi.le
  apply tendsto_integral_tangential_zero_of_local_energy_bound hus Ps P hP a hr
    (Eventually.of_forall fun _ => hball) (B := (μ : Measure E).real univ + 1) _ hscore
  filter_upwards [hb] with i hi
  exact (setIntegral_mono_set (integrable_weakEnergyDensity (hus i))
    (Eventually.of_forall fun y => weakEnergyDensity_nonneg (hus i) y)
    (Eventually.of_forall fun y hy => hball hy)).trans hi

end DeGiorgi
