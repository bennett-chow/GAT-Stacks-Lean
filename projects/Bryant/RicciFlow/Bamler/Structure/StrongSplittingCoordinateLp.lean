/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientLp
import RicciFlow.Analysis.Heat.Evolving.SmoothLpPoincare

/-! # Higher-power bounds for actual strong splitting coordinates

The Poincare and gradient-norm bounds used in the proof of Bamler III,
arXiv:2009.03243v2, `eq_yi_2m_bound`. These are upper moment bounds;
closeness to the higher Gaussian moments requires additional Gram control.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Poincare and the actual gradient estimate give a uniform squared
coordinate Lp bound on the closed epsilon band. Every dimension is included;
the mean is the strong map's original exact zero normalization. -/
theorem IsStrongSplittingMap.coordinate_lp_sq_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t p : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hp : p ∈ Icc (2 : ℝ) ε⁻¹) (i : Fin k) :
    (lpNorm (y i t) (ENNReal.ofReal p) (conjugateKernelMeasure S.base.metric K T z t)) ^ 2 ≤
      2 * (p - 1) * (T - t) * (1 + δ) := by
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have htδ := (Icc_subset_Icc hstart hend) ht
  have htT : t < T := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  have hu : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
    ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))
  have hSR (q : ℝ) (hq : q ∈ Ioo t T) (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (S.base.metric q) x V V ≤
        deriv (fun v => (S.base.metric v).inner x V V) q := by
    have hm := metricDerivAt S hS ⟨q, hflow ⟨htδ.1.trans_lt hq.1, hq.2⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) x (vec2 V V)) q at hm
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv.ge
  have hb := kernel_lp_poincare_ge_two_of_mean_zero_smooth hK hg (ha.trans htδ.1)
    htT hTb (y i t) hu hSR z (hy.mean i t htδ) hp.1
  have hsq := (sq_le_sq₀ lpNorm_nonneg
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) lpNorm_nonneg)).mpr hb
  have hp1 : 0 ≤ 2 * (p - 1) := by linarith only [hp.1]
  rw [mul_pow, mul_pow, Real.sq_sqrt hp1, Real.sq_sqrt (sub_pos.mpr htT).le] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (hy.gradient_lp_sq_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hε hsmall hr ht ⟨by linarith only [hp.1], hp.2⟩ i)
    (mul_nonneg hp1 (sub_pos.mpr htT).le))

/-- All positive even moments in the admissible exponent range have an
explicit Gaussian-order upper bound, uniform on the closed epsilon band.
This estimate does not assert closeness to the Gaussian moment. -/
theorem IsStrongSplittingMap.even_moment_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hm : 1 ≤ m) (hmp : (2 * m : ℝ) ≤ ε⁻¹) (i : Fin k) :
    (∫ x, y i t x ^ (2 * m) ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (2 * (2 * m - 1) * (T - t) * (1 + δ)) ^ m := by
  have hp : 2 ≤ (2 * m : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hm
  have hb := hy.coordinate_lp_sq_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hε hsmall hr ht ⟨hp, hmp⟩ i
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    refine ⟨?_, ?_⟩
    · exact (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T).trans ht.1
    · exact ht.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have hu : Continuous (y i t) := (contMDiffOn_univ.mp
    ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))).continuous
  have hid := lpNorm_rpow_eq_integral_of_nonneg hu.abs.aestronglyMeasurable
    (fun x => abs_nonneg (y i t x)) (show 0 < ((2 * m : ℕ) : ℝ) by positivity)
    (μ := conjugateKernelMeasure S.base.metric K T z t)
  simp only [Real.rpow_natCast] at hid
  simp only [lpNorm_fun_abs hu.aestronglyMeasurable, pow_mul, sq_abs,
    Nat.cast_mul, Nat.cast_ofNat] at hid
  simp only [pow_mul]
  rw [← hid]
  exact pow_le_pow_left₀ (sq_nonneg _) hb m

end RicciFlow.Bamler.Structure
