/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# A uniform supremum estimate for weak Sobolev representatives

The pinned Euclidean Morrey theorem supplies a Hölder constant before the input
function is chosen. Averaging this oscillation estimate over the inner ball and
applying the finite-measure `Lᵖ` to `L¹` bound gives a supremum constant with the
same quantifier order. No smoothness of the Sobolev input is assumed.

For globally smooth functions the pinned public theorem
`EuclideanMorrey.smooth_morrey_sup_bound_uniform` already gives a uniform estimate.
This module provides the representative estimate for actual weak `W¹,p` witnesses.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey

private theorem integral_norm_le_lp_mul_measure
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 < p) {u : X → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) :
    ∫ y, ‖u y‖ ∂μ ≤ (eLpNorm u (ENNReal.ofReal p) μ).toReal *
      (μ.real univ) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have he : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp.le
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpe hu.aestronglyMeasurable
  simp only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le] at h
  have ht : eLpNorm u (ENNReal.ofReal p) μ * (μ univ) ^ (1 - 1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top hu.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top _ _))
  have hr := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable] at hr
  simpa only [integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable,
    measureReal_def] using hr

/-- A constant chosen before the Sobolev function controls a continuous representative
on the concentric quarter ball by the function and weak-gradient `Lᵖ` norms. -/
theorem morrey_sup_bound_uniform
    {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}
        (hu : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ R)),
        ∃ ũ : EuclideanSpace ℝ (Fin d) → ℝ,
          Continuous ũ ∧
          (∀ᵐ z ∂(volume.restrict (Metric.ball x₀ (R / 4))), ũ z = u z) ∧
          ∀ x ∈ Metric.ball x₀ (R / 4), ‖ũ x‖ ≤ C *
            ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal +
             (eLpNorm (fun z => ‖hu.weakGrad z‖) (ENNReal.ofReal p)
               (volume.restrict (Metric.ball x₀ R))).toReal) := by
  obtain ⟨H, hH, hMorrey⟩ := morrey_holder_representative_uniform hp hR (x₀ := x₀)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hp1 : 1 < p := hd1.trans_lt hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα : 0 ≤ 1 - (d : ℝ) / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp.le
  have hR4 : 0 < R / 4 := by positivity
  let μ := volume.restrict (Metric.ball x₀ (R / 4))
  let ν := volume.restrict (Metric.ball x₀ R)
  let v : ℝ := μ.real univ
  have hμfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure μ := hμfinite
  have hv : 0 < v := by
    dsimp only [v, μ, measureReal_def]
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hR4).ne' measure_ball_lt_top.ne
  let A : ℝ := H * R ^ (1 - (d : ℝ) / p)
  let B : ℝ := v ^ (1 - 1 / p) / v
  have hA : 0 ≤ A := mul_nonneg hH (Real.rpow_nonneg hR.le _)
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg hv.le _) hv.le
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, hae, hHolder⟩ := hMorrey hu
  refine ⟨ũ, hũ, hae, ?_⟩
  intro x hx
  let N : ℝ := (eLpNorm u (ENNReal.ofReal p) ν).toReal
  let G : ℝ := (eLpNorm (fun z => ‖hu.weakGrad z‖) (ENNReal.ofReal p) ν).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hsub : Metric.ball x₀ (R / 4) ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball (by linarith)
  have hμν : μ ≤ ν := Measure.restrict_mono hsub le_rfl
  have huμ : MemLp u (ENNReal.ofReal p) μ := hu.memLp.mono_measure hμν
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le
  have hintu : Integrable u μ := huμ.integrable hpe
  have hosc (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.ball x₀ (R / 4)) :
      ‖ũ x - ũ y‖ ≤ A * G := by
    have hdist : dist x y ≤ R := by
      have hx' := Metric.mem_ball.mp hx
      have hy' := Metric.mem_ball.mp hy
      have ht := dist_triangle x x₀ y
      rw [dist_comm x₀ y] at ht
      linarith
    have hrpow := Real.rpow_le_rpow dist_nonneg hdist hα
    exact (hHolder x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hH) hG)
  have hpoint : ∀ᵐ y ∂μ, ‖ũ x‖ ≤ ‖u y‖ + A * G := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y he hy
    calc
      ‖ũ x‖ = ‖(ũ x - ũ y) + ũ y‖ := by rw [sub_add_cancel]
      _ ≤ ‖ũ x - ũ y‖ + ‖ũ y‖ := norm_add_le _ _
      _ ≤ A * G + ‖ũ y‖ := add_le_add (hosc y hy) le_rfl
      _ = ‖u y‖ + A * G := by rw [he, add_comm]
  have hi := integral_mono_ae (integrable_const ‖ũ x‖)
    (hintu.norm.add (integrable_const (A * G))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add hintu.norm (integrable_const (A * G))] at hi
  simp only [integral_const, smul_eq_mul] at hi
  have hsmall : (eLpNorm u (ENNReal.ofReal p) μ).toReal ≤ N :=
    ENNReal.toReal_mono hu.memLp.eLpNorm_ne_top (eLpNorm_mono_measure u hμν)
  have hLp : ∫ y, ‖u y‖ ∂μ ≤ N * v ^ (1 - 1 / p) :=
    (integral_norm_le_lp_mul_measure hp1 huμ).trans
      (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hv.le _))
  have hvB : v * B = v ^ (1 - 1 / p) := by
    dsimp [B]
    field_simp
  have hscaled : v * ‖ũ x‖ ≤ v * (B * N + A * G) := by
    calc
      v * ‖ũ x‖ ≤ (∫ y, ‖u y‖ ∂μ) + v * (A * G) := hi
      _ ≤ N * v ^ (1 - 1 / p) + v * (A * G) := add_le_add hLp le_rfl
      _ = v * (B * N + A * G) := by rw [← hvB]; ring
  have hux := (mul_le_mul_iff_right₀ hv).mp hscaled
  change ‖ũ x‖ ≤ (A + B) * (N + G)
  nlinarith [mul_nonneg hA hN, mul_nonneg hB hG]

end DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey
