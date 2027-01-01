/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityAnchoredSpacetime
import Mathlib.MeasureTheory.Measure.Prod

/-! # Local squared coordinate energy from a bounded spatial anchor -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

private theorem anchored_eLpNorm_two_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → ℝ)
    (hv : AEStronglyMeasurable v μ) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal ((v x) ^ 2) ∂μ := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hv
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
    Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hh

/-- Slice-wise smoothness and one fixed bounded positive-volume anchor turn
finite spatial gradient energy into finite time-integrated squared L2 norm.
There is no global coordinate moment or joint smoothness assumption. -/
theorem anchored_poincare_spacetime_norm_lt_top
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    {d : ℕ} [NeZero d] {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hCD : C ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hpos : 0 < volume C) {M : ℝ} (hM : 0 ≤ M)
    (u : T → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (hb : ∀ t, ∀ x ∈ C, |u t x| ≤ M)
    (henergy : (∫⁻ t, eLpNorm (fun x => ‖fderiv ℝ (u t) x‖) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 ∂τ) < ⊤) :
    (∫⁻ t, eLpNorm (u t) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 ∂τ) < ⊤ := by
  have hvol : volume C ≠ ⊤ := ne_of_lt <|
    lt_of_le_of_lt (measure_mono hCD) (measure_ball_lt_top)
  exact anchored_squared_energy_lt_top τ _ _ ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol)
    (ne_of_gt (ENNReal.rpow_pos_of_nonneg hpos (by positivity)))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_of_lt (measure_ball_lt_top)))
    (fun t => anchored_poincare_smooth_unitBall hC hCD hM (hu t) (hb t)) henergy

/-- The ordinary iterated squared coordinate integral is finite. Only the
spatial derivative energy is assumed; the coordinate moment is a conclusion. -/
theorem anchored_poincare_spacetime_lintegral_lt_top
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    {d : ℕ} [NeZero d] {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hCD : C ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hpos : 0 < volume C) {M : ℝ} (hM : 0 ≤ M)
    (u : T → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (hb : ∀ t, ∀ x ∈ C, |u t x| ≤ M)
    (henergy : (∫⁻ t, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (‖fderiv ℝ (u t) x‖ ^ 2) ∂volume ∂τ) < ⊤) :
    (∫⁻ t, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal ((u t x) ^ 2) ∂volume ∂τ) < ⊤ := by
  have hg (t : T) : AEStronglyMeasurable (fun x => ‖fderiv ℝ (u t) x‖)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    ((hu t).continuous_fderiv (by norm_num)).norm.aestronglyMeasurable
  have he : (∫⁻ t, eLpNorm (fun x => ‖fderiv ℝ (u t) x‖) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 ∂τ) < ⊤ := by
    simpa only [anchored_eLpNorm_two_sq _ _ (hg _)] using henergy
  have hh := anchored_poincare_spacetime_norm_lt_top τ hC hCD hpos hM u hu hb he
  simpa only [anchored_eLpNorm_two_sq _ _ (hu _).continuous.aestronglyMeasurable] using hh

/-- With joint measurability (for example from separate continuity), the
anchored conclusion is genuine spacetime L2 membership for fixed volume. -/
theorem anchored_poincare_spacetime_memLp
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    {d : ℕ} [NeZero d] {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hCD : C ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hpos : 0 < volume C) {M : ℝ} (hM : 0 ≤ M)
    (u : T → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (hb : ∀ t, ∀ x ∈ C, |u t x| ≤ M)
    (hmeas : Measurable (Function.uncurry u))
    (henergy : (∫⁻ t, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (‖fderiv ℝ (u t) x‖ ^ 2) ∂volume ∂τ) < ⊤) :
    MemLp (Function.uncurry u) 2
      (τ.prod (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  let μ := τ.prod (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hi := anchored_poincare_spacetime_lintegral_lt_top τ hC hCD hpos hM u hu hb henergy
  have hp : (∫⁻ z, ENNReal.ofReal ((Function.uncurry u z) ^ 2) ∂μ) < ⊤ :=
    (lintegral_prod_le _).trans_lt hi
  change eLpNorm (Function.uncurry u) 2 μ < ⊤
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (μ := μ) (by norm_num) hmeas.aestronglyMeasurable
  have heq : eLpNorm (Function.uncurry u) 2 μ ^ 2 =
      ∫⁻ z, ENNReal.ofReal ((Function.uncurry u z) ^ 2) ∂μ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using he
  have hsq : eLpNorm (Function.uncurry u) 2 μ ^ 2 < ⊤ := heq.trans_lt hp
  simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using hsq

end RicciFlow.VolumeDichotomy
