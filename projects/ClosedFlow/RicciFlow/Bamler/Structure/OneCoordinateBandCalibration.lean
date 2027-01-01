/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingSubband
import RicciFlow.Analysis.Heat.Evolving.MomentMeanCalibration
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Recalibrating the first actual coordinate between Gram bands

In the two-coordinate transformation the first canonical row at tolerance
η need not be the canonical row at the stronger tolerance κ. Their positive
scalar ratio satisfies c² μ=1, where μ is the actual η-band mean of the κ
row. This estimate derives the new error from the original strong map;
it does not assume that the recalibrated coordinate is strongly split.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Recalibration to the ACTUAL η-band mean costs at most
2κ(1+Lθ/Lη) on any intermediate θ-band. No error or strong-splitting
hypothesis on c z is used. The scalar c is specified by its exact
normalization equation, as supplied by the two canonical first rows. -/
theorem one_coordinate_calibrated_subband_gram_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b κ θ η c : ℝ} {p : M} {z : Fin 1 → ℝ → M → ℝ}
    (hz : IsStrongSplittingMap g K 0 κ 1 p z)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart 0 κ 1) (hTb : 0 ≤ b)
    (hκ : 0 < κ) (hκθ : κ ≤ θ) (hθη : θ ≤ η) (hη : η < 1)
    (hbudget : κ ≤ (η⁻¹ - η) / 2)
    (hnormalize : c ^ 2 * ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      normGradSqFun (g t) (z 0 t) x ∂conjugateKernelMeasure g K 0 p t) = 1) :
    c ^ 2 ≤ 2 ∧
    (∫ t in (-(θ⁻¹))..(-θ), ∫ x,
      |normGradSqFun (g t) (c • z 0 t) x - 1|
        ∂conjugateKernelMeasure g K 0 p t) ≤
      2 * (1 + (θ⁻¹ - θ) / (η⁻¹ - η)) * κ := by
  have hθ : 0 < θ := hκ.trans_le hκθ
  have hη0 : 0 < η := hθ.trans_le hθη
  have hθ1 : θ < 1 := hθη.trans_lt hη
  have hκ1 : κ < 1 := hκθ.trans_lt hθ1
  let s := -(θ⁻¹)
  let d := -θ
  let v := -(η⁻¹)
  let w := -η
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G := fun t x => normGradSqFun (g t) (z 0 t) x
  let μ := L⁻¹ * ∫ t in v..w, ∫ x, G t x ∂ν t
  have hL : 0 < L := sub_pos.mpr (hη.trans ((one_lt_inv₀ hη0).mpr hη))
  have hsv : s ≤ v := neg_le_neg (inv_anti₀ hθ hθη)
  have hvw : v < w := neg_lt_neg (hη.trans ((one_lt_inv₀ hη0).mpr hη))
  have hwd : w ≤ d := neg_le_neg hθη
  have hsd : s < d := neg_lt_neg (hθ1.trans ((one_lt_inv₀ hθ).mpr hθ1))
  have hd0 : d < 0 := neg_neg_of_pos hθ
  have hθlength : 0 ≤ θ⁻¹ - θ :=
    sub_nonneg.mpr (hθ1.le.trans ((one_lt_inv₀ hθ).mpr hθ1).le)
  have hstart : splittingStart 0 κ 1 ≤ s := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub, s] using
      neg_le_neg (inv_anti₀ hκ hκθ)
  have hend : d ≤ splittingEnd 0 κ 1 := by
    simpa only [splittingEnd, one_pow, mul_one, zero_sub, d] using neg_le_neg hκθ
  have hsub : Icc s d ⊆ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) :=
    Icc_subset_Icc hstart hend
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨ha.trans (hstart.trans ht.1), (ht.2.trans hd0.le).trans hTb⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hzs := (hz.smooth 0).mono (prod_mono hsub Subset.rfl)
  have hGc : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric (z 0) hzs
  have hweak := hz.isWeakSplittingMap hκ hκ1 (by norm_num : (0 : ℝ) < 1)
  have hE : (∫ t in s..d, ∫ x, |G t x - 1| ∂ν t) ≤ κ := by
    have h := hweak.gram_integral_le_subband hK hg ha hTb hκ hκ1
      (by norm_num : (0 : ℝ) < 1) hstart hsd.le hend 0 0
    simp only [ite_true, one_pow, mul_one] at h
    exact h
  have hEη : (∫ t in v..w, ∫ x, |G t x - 1| ∂ν t) ≤ κ := by
    have h := hweak.gram_integral_le_subband hK hg ha hTb hκ hκ1
      (by norm_num : (0 : ℝ) < 1) (hstart.trans hsv) hvw.le (hwd.trans hend) 0 0
    simp only [ite_true, one_pow, mul_one] at h
    exact h
  have hm := abs_moving_integral_sub_const_mul_length_le hK hg
    (ha.trans (hstart.trans hsv)) hvw.le (hwd.trans_lt hd0) hTb p G
    (hGc.mono (prod_mono (Icc_subset_Icc hsv hwd) Subset.rfl)) 1
  have hμ : 1 / 2 ≤ μ := by
    have hlow := (abs_le.mp (hm.trans hEη)).1
    have hwv : w - v = L := by dsimp only [w, v, L]; ring
    rw [hwv, one_mul] at hlow
    have hb : κ ≤ L / 2 := hbudget
    dsimp only [μ]
    have hh : L / 2 ≤ ∫ t in v..w, ∫ x, G t x ∂ν t := by linarith only [hlow, hb]
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hL.le)
    rw [← mul_div_assoc, inv_mul_cancel₀ hL.ne'] at hh'
    exact hh'
  have hnorm : c ^ 2 * μ = 1 := hnormalize
  have hc : c ^ 2 ≤ 2 := by nlinarith only [hμ, hnorm, sq_nonneg c]
  have hcal := moving_integral_error_about_subband_mean_le hK hg
    (ha.trans hstart) hsv hvw hwd hd0 hTb p G hGc 1
  have hcal' : (∫ t in s..d, ∫ x, |G t x - μ| ∂ν t) ≤
      (1 + (θ⁻¹ - θ) / L) * κ := by
    have hwv : w - v = L := by dsimp only [w, v, L]; ring
    have hds : d - s = θ⁻¹ - θ := by dsimp only [d, s]; ring
    rw [hwv, hds] at hcal
    change (∫ t in s..d, ∫ x, |G t x - (∫ t in v..w, ∫ x, G t x ∂ν t) / L|
      ∂ν t) ≤ _ at hcal
    have heq : (∫ t in v..w, ∫ x, G t x ∂ν t) / L = μ := by dsimp only [μ]; ring
    rw [heq] at hcal
    exact hcal.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      |normGradSqFun (g t) (c • z 0 t) x - 1| = c ^ 2 * |G t x - μ| := by
    have hdiff := (splitting_component_contMDiff (hz.smooth 0) (hsub ht)).mdifferentiableAt
      (x := x) (by simp)
    have hs : gradientFun (g t) (c • z 0 t) x = c • gradientFun (g t) (z 0 t) x :=
      gradientFun_const_smul (g t) c hdiff
    have key : ∀ X : ℝ, |c * (c * X) - 1| = c ^ 2 * |X - μ| := fun X => by
      rw [← hnorm, show c * (c * X) - c ^ 2 * μ = c ^ 2 * (X - μ) by ring, abs_mul,
        abs_of_nonneg (sq_nonneg c)]
    change |(g t).inner x (gradientFun (g t) (c • z 0 t) x)
      (gradientFun (g t) (c • z 0 t) x) - 1| =
      c ^ 2 * |(g t).inner x (gradientFun (g t) (z 0 t) x)
        (gradientFun (g t) (z 0 t) x) - μ|
    rw [hs]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact key _
  have heq : (∫ t in s..d, ∫ x,
      |normGradSqFun (g t) (c • z 0 t) x - 1| ∂ν t) =
      c ^ 2 * (∫ t in s..d, ∫ x, |G t x - μ| ∂ν t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    beta_reduce
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (hpoint t (by simpa only [uIcc_of_le hsd.le] using ht))
  refine ⟨hc, heq.le.trans ?_⟩
  have hX : 0 ≤ (1 + (θ⁻¹ - θ) / L) * κ := by positivity
  refine (mul_le_mul_of_nonneg_left hcal' (sq_nonneg c)).trans
    ((mul_le_mul_of_nonneg_right hc hX).trans_eq ?_)
  dsimp only [L]
  ring
end RicciFlow.Bamler.Structure
