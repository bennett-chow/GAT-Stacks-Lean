/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import Mathlib.Topology.MetricSpace.HausdorffDistance
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-!
# Distance bounds for absolutely continuous interpolation

A sliding closed subinterval controls the pointwise discrepancy between two
actual absolutely continuous curves by their derivative energy and L2
separation. This includes both interval endpoints. The affine interpolant may
leave the boundary images; its distance from their union is bounded explicitly.
No target projection or target-valued extension is asserted.
-/

noncomputable section

open Set MeasureTheory Filter Metric

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem norm_add_sq_le_two (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v),
    norm_nonneg u, norm_nonneg v]

private theorem ac_displacement_sq_le_global_energy
    {u : ℝ → F} {a b c ε s z : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hac : a ≤ c) (hcb : c + ε ≤ b)
    (hs : s ∈ Icc c (c + ε)) (hz : z ∈ Icc c (c + ε)) :
    ‖u s - u z‖ ^ 2 ≤ ε * (∫ q in Icc a b, ‖deriv u q‖ ^ 2) := by
  have hcc : c ≤ c + ε := by linarith
  have hab : a ≤ b := hac.trans (hcc.trans hcb)
  have hsub : Icc c (c + ε) ⊆ Icc a b := Icc_subset_Icc hac hcb
  have hul : AbsolutelyContinuousOnInterval u c (c + ε) := hu.mono (by
    simpa only [uIcc_of_le hcc, uIcc_of_le hab] using hsub)
  have hdul : MemLp (deriv u) 2 (volume.restrict (Icc c (c + ε))) :=
    hdu.mono_measure (Measure.restrict_mono_set volume hsub)
  have hlocal :=
    norm_sub_sq_le_mul_integral_norm_deriv_sq_of_absolutelyContinuousOnInterval
      hul hdul hs hz
  rw [intervalIntegral.integral_of_le hcc, ← integral_Icc_eq_integral_Ioc] at hlocal
  have hmono : (∫ q in Icc c (c + ε), ‖deriv u q‖ ^ 2) ≤
      ∫ q in Icc a b, ‖deriv u q‖ ^ 2 :=
    setIntegral_mono_set hdu.norm.integrable_sq
      (Eventually.of_forall fun q => sq_nonneg ‖deriv u q‖) hsub.eventuallySubset
  calc
    _ ≤ ε * (∫ q in Icc c (c + ε), ‖deriv u q‖ ^ 2) := by
      simpa only [add_sub_cancel_left] using hlocal
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hε.le

/-- A uniform pointwise discrepancy bound for two actual AC curves. The
parameter `ε` is any positive number no longer than their interval. -/
theorem norm_sub_sq_le_ac_energy_and_discrepancy
    {u v : ℝ → F} {a b ε s : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) (hs : s ∈ Icc a b) :
    ‖u s - v s‖ ^ 2 ≤
      4 * ε * ((∫ q in Icc a b, ‖deriv u q‖ ^ 2) +
        ∫ q in Icc a b, ‖deriv v q‖ ^ 2) +
      2 * ε⁻¹ * (∫ q in Icc a b, ‖u q - v q‖ ^ 2) := by
  have hab : a ≤ b := hs.1.trans hs.2
  let c := min s (b - ε)
  have hac : a ≤ c := le_min hs.1 (by linarith)
  have hcb : c + ε ≤ b := by dsimp only [c]; linarith [min_le_right s (b - ε)]
  have hcc : c ≤ c + ε := by linarith
  have hsc : s ∈ Icc c (c + ε) := by
    refine ⟨min_le_left _ _, ?_⟩
    dsimp only [c]
    rcases le_total s (b - ε) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [hs.2]
  have hsub : Icc c (c + ε) ⊆ Icc a b := Icc_subset_Icc hac hcb
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab] using hu.continuousOn
  have hvc : ContinuousOn v (Icc a b) := by
    simpa only [uIcc_of_le hab] using hv.continuousOn
  have hdiff : IntegrableOn (fun q => ‖u q - v q‖ ^ 2) (Icc a b) :=
    ((huc.sub hvc).memLp_restrict_compact isCompact_Icc 2).norm.integrable_sq
  have hdiffl : IntegrableOn (fun q => ‖u q - v q‖ ^ 2) (Icc c (c + ε)) :=
    hdiff.mono_set hsub
  let E := (∫ q in Icc a b, ‖deriv u q‖ ^ 2) +
    ∫ q in Icc a b, ‖deriv v q‖ ^ 2
  have hpoint (z : ℝ) (hz : z ∈ Icc c (c + ε)) :
      ‖u s - v s‖ ^ 2 ≤ 2 * ‖u z - v z‖ ^ 2 + 4 * ε * E := by
    have hU := ac_displacement_sq_le_global_energy hu hdu hε hac hcb hsc hz
    have hV := ac_displacement_sq_le_global_energy hv hdv hε hac hcb hsc hz
    have hdiffsplit := norm_add_sq_le_two (u s - u z) (-(v s - v z))
    have hsplit := norm_add_sq_le_two
      ((u s - u z) - (v s - v z)) (u z - v z)
    have heq : ((u s - u z) - (v s - v z)) + (u z - v z) = u s - v s := by abel
    rw [heq] at hsplit
    simp only [← sub_eq_add_neg, norm_neg] at hdiffsplit
    dsimp only [E]
    nlinarith [hdiffsplit, hsplit]
  have hint : (∫ z in Icc c (c + ε), ‖u s - v s‖ ^ 2) ≤
      ∫ z in Icc c (c + ε), 2 * ‖u z - v z‖ ^ 2 + 4 * ε * E := by
    apply integral_mono_ae (integrable_const _)
      ((hdiffl.const_mul 2).add (integrable_const _))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact hpoint z hz
  have hmeasure : (volume.restrict (Icc c (c + ε))).real univ = ε := by
    rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hε.le]
  rw [integral_const, integral_add (hdiffl.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, hmeasure] at hint
  simp only [smul_eq_mul] at hint
  have hDmono : (∫ z in Icc c (c + ε), ‖u z - v z‖ ^ 2) ≤
      ∫ z in Icc a b, ‖u z - v z‖ ^ 2 :=
    setIntegral_mono_set hdiff
      (Eventually.of_forall fun z => sq_nonneg ‖u z - v z‖) hsub.eventuallySubset
  apply (mul_le_mul_iff_right₀ hε).mp
  calc
    ε * ‖u s - v s‖ ^ 2 ≤
        2 * (∫ z in Icc c (c + ε), ‖u z - v z‖ ^ 2) + ε * (4 * ε * E) := hint
    _ ≤ 2 * (∫ z in Icc a b, ‖u z - v z‖ ^ 2) + ε * (4 * ε * E) := by
      gcongr
    _ = _ := by
      dsimp only [E]
      field_simp [hε.ne']
      ring

/-- Distance-to-image control for the literal rectangle interpolant. All four
closed edges are included. The target is the actual union of both curve images. -/
theorem infDist_affine_interpolation_sq_le_ac_energy_and_discrepancy
    {u v : ℝ → F} {a b ε h s t : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) (hh : 0 < h)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc 0 h) :
    infDist ((1 - t / h) • u s + (t / h) • v s)
      (u '' Icc a b ∪ v '' Icc a b) ^ 2 ≤
      4 * ε * ((∫ q in Icc a b, ‖deriv u q‖ ^ 2) +
        ∫ q in Icc a b, ‖deriv v q‖ ^ 2) +
      2 * ε⁻¹ * (∫ q in Icc a b, ‖u q - v q‖ ^ 2) := by
  have hratio : t / h ∈ Icc 0 1 :=
    ⟨div_nonneg ht.1 hh.le, (div_le_one hh).2 ht.2⟩
  have heq : ((1 - t / h) • u s + (t / h) • v s) - u s =
      (t / h) • (v s - u s) := by module
  have hdist : dist ((1 - t / h) • u s + (t / h) • v s) (u s) ≤ ‖u s - v s‖ := by
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio.1,
      norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) hratio.2
  have hinf : infDist ((1 - t / h) • u s + (t / h) • v s)
      (u '' Icc a b ∪ v '' Icc a b) ≤ ‖u s - v s‖ :=
    (Metric.infDist_le_dist_of_mem (x := (1 - t / h) • u s + (t / h) • v s)
      (show u s ∈ u '' Icc a b ∪ v '' Icc a b from
        Or.inl (mem_image_of_mem u hs))).trans hdist
  exact ((sq_le_sq₀ infDist_nonneg (norm_nonneg _)).2 hinf).trans
    (norm_sub_sq_le_ac_energy_and_discrepancy hu hv hdu hdv hε hεab hs)

end DifferentialGeometry.Analysis

end
