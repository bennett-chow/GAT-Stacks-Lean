/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.BallMeasureTransfer
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Ball variance transfer from any finite-dimensional inner-product model

An orthonormal coordinate change preserves both volume and derivative norm.
The transferred constant therefore uses the actual model dimension without
changing the given inner product or assuming a preferred Euclidean model.
-/

noncomputable section
open Set MeasureTheory
namespace DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Euclidean-ball variance transfer in an arbitrary finite-dimensional
real inner-product space, with the given norm and its associated volume. -/
theorem integral_norm_sub_average_sq_le_of_innerProduct_ball_pushforward
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {F : E → M} {c : E} {r : ℝ} (hF : Measurable F)
    {A B L : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hlower : ENNReal.ofReal A • μ ≤ Measure.map F (volume.restrict (Metric.ball c r)))
    (hupper : Measure.map F (volume.restrict (Metric.ball c r)) ≤ ENNReal.ofReal B • μ)
    {f : M → ℝ} (hf : MemLp f 2 μ) (hu : ContDiff ℝ 1 (f ∘ F))
    {q : M → ℝ} (hq : Integrable q μ) (hqnonneg : ∀ y, 0 ≤ q y)
    (hderiv : ∀ x ∈ Metric.ball c r, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ L * q (F x)) :
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      ((2 : ℝ) ^ (Module.finrank ℝ E + 1) * r ^ 2 * L * B / A) * ∫ y, q y ∂μ := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have hball : e ⁻¹' Metric.ball c r = Metric.ball (e.symm c) r := by
    ext x
    simp only [mem_preimage, Metric.mem_ball]
    rw [← e.apply_symm_apply c, e.isometry.dist_eq]
    simp only [e.symm_apply_apply]
  have hmap : Measure.map (F ∘ e) (volume.restrict (Metric.ball (e.symm c) r)) =
      Measure.map F (volume.restrict (Metric.ball c r)) := by
    have hm := (e.measurePreserving.restrict_preimage
      (s := Metric.ball c r) measurableSet_ball).map_eq
    rw [hball] at hm
    rw [← Measure.map_map hF e.continuous.measurable, hm]
  have hu' : ContDiff ℝ 1 (f ∘ (F ∘ e)) := hu.comp e.contDiff
  apply integral_norm_sub_average_sq_le_of_ball_pushforward μ
    (hF.comp e.continuous.measurable).aemeasurable hA hB hL
    (hmap.symm ▸ hlower) (hmap.symm ▸ hupper) hf hu' hq hqnonneg
  intro x hx
  have hx' : e x ∈ Metric.ball c r := by rwa [← hball] at hx
  have hd : fderiv ℝ (f ∘ (F ∘ e)) x =
      (fderiv ℝ (f ∘ F) (e x)).comp (e : _ →L[ℝ] E) := by
    simpa only [Function.comp_assoc] using
      (hu.differentiable (by norm_num) (e x)).hasFDerivAt.comp x
        (e.toContinuousLinearEquiv.hasFDerivAt)
      |>.fderiv
  rw [hd, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact hderiv (e x) hx'

/-- A common positive measure scale cancels. This version is useful when
geometric multiplicity estimates naturally carry the total base volume. -/
theorem integral_norm_sub_average_sq_le_of_scaled_ball_pushforward
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {F : E → M} {c : E} {r : ℝ} (hF : Measurable F)
    {a b C L : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hlower : ENNReal.ofReal a • μ ≤
      ENNReal.ofReal b • Measure.map F (volume.restrict (Metric.ball c r)))
    (hupper : ENNReal.ofReal b • Measure.map F (volume.restrict (Metric.ball c r)) ≤
      ENNReal.ofReal (C * a) • μ)
    {f : M → ℝ} (hf : MemLp f 2 μ) (hu : ContDiff ℝ 1 (f ∘ F))
    {q : M → ℝ} (hq : Integrable q μ) (hqnonneg : ∀ y, 0 ≤ q y)
    (hderiv : ∀ x ∈ Metric.ball c r, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ L * q (F x)) :
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      ((2 : ℝ) ^ (Module.finrank ℝ E + 1) * r ^ 2 * L * C) * ∫ y, q y ∂μ := by
  have hcancel (ν : Measure M) : ENNReal.ofReal b • (ENNReal.ofReal (a / b) • ν) =
      ENNReal.ofReal a • ν := by
    rw [← mul_smul, ← ENNReal.ofReal_mul hb.le]
    congr 2
    field_simp
  have hlo : ENNReal.ofReal (a / b) • μ ≤
      Measure.map F (volume.restrict (Metric.ball c r)) := by
    apply Measure.le_iff.mpr
    intro s hs
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top).mp
    have hh := Measure.le_iff.mp hlower s hs
    simpa only [← hcancel μ, Measure.smul_apply, smul_eq_mul] using hh
  have hhi : Measure.map F (volume.restrict (Metric.ball c r)) ≤
      ENNReal.ofReal (C * a / b) • μ := by
    apply Measure.le_iff.mpr
    intro s hs
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top).mp
    have hh := Measure.le_iff.mp hupper s hs
    have hc : ENNReal.ofReal b * ENNReal.ofReal (C * a / b) = ENNReal.ofReal (C * a) := by
      rw [← ENNReal.ofReal_mul hb.le]
      congr 1
      field_simp
    simpa only [Measure.smul_apply, smul_eq_mul, ← mul_assoc, hc] using hh
  have hh := integral_norm_sub_average_sq_le_of_innerProduct_ball_pushforward μ hF
    (div_pos ha hb) (by positivity : 0 ≤ C * a / b) hL hlo hhi hf hu hq hqnonneg hderiv
  convert hh using 1
  field_simp

end DifferentialGeometry.Analysis.Sobolev
