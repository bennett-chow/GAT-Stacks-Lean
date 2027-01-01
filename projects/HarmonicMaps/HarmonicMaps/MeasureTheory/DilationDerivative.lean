/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SpatialWeightedIntegral

/-!
# Dilation derivatives against locally finite measures

A compactly supported smooth profile may be differentiated after integration
against a measure finite on compact sets. On a neighborhood of a positive scale,
all moving supports lie in one fixed compact ball; no global mass bound is needed.
-/
open Filter Set
open scoped Topology
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- Differentiate a compactly supported C¹ profile under positive dilation against
an arbitrary measure finite on compact sets. -/
theorem hasDerivAt_integral_comp_smul_of_hasCompactSupport
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ x, φ (s • x) ∂μ)
      (∫ x, fderiv ℝ φ (t • x) x ∂μ) t := by
  obtain ⟨C, hC⟩ := hφc.isBounded.exists_norm_le
  let R : ℝ := 2 * (|C| + 1) / t
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := μ)⟩
  have hout (s : ℝ) (hs : t / 2 ≤ s) (x : E) (hx : x ∉ K) :
      s • x ∉ tsupport φ := by
    have hxR : R < ‖x‖ := lt_of_not_ge (by
      simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx)
    have hs0 : 0 < s := (half_pos ht).trans_le hs
    have hprod : t / 2 * R = |C| + 1 := by dsimp only [R]; field_simp
    intro hm
    have hbound := hC (s • x) hm
    rw [norm_smul, Real.norm_of_nonneg hs0.le] at hbound
    have hl := mul_lt_mul_of_pos_left hxR (half_pos ht)
    have hl' := mul_le_mul_of_nonneg_right hs (norm_nonneg x)
    linarith [le_abs_self C]
  have heq (s : ℝ) (hs : t / 2 ≤ s) :
      (∫ x in K, φ (s • x) ∂μ) = ∫ x, φ (s • x) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (hout s hs x hx)
  have hbound : ∀ᵐ x ∂μ.restrict K, ‖x‖ ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  have hi := hasDerivAt_integral_mul_comp_smul_of_contDiff
    (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) (μ.restrict K))
    (q := fun x => x) (by fun_prop) hbound hφ t
  simp only [one_mul] at hi
  have hd : (∫ x in K, fderiv ℝ φ (t • x) x ∂μ) =
      ∫ x, fderiv ℝ φ (t • x) x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (hout t (by linarith) x hx), zero_apply]
  rw [hd] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith)] with s hs
  exact (heq s hs.le).symm
end MeasureTheory
