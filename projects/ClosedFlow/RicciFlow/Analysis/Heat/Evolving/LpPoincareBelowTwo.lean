/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.L1Poincare
import RicciFlow.Analysis.Heat.Evolving.C1Poincare
import RicciFlow.Probability.Median
import RicciFlow.MeasureTheory.Integral.FirstPowerHolder
import RicciFlow.MeasureTheory.Integral.PositivePartCombination
import RicciFlow.Geometry.Operator.Gradient.PositivePartPower

/-! # Median proof of the C1 Poincare inequality

The lower-exponent route of EntropyRevision Theorem lp-poincare. The median
bound actually holds for every real p>1; the full family selects it below two.
All applications retain the same supplied K/hK. No kernel existence is claimed. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold ProbabilityTheory
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private theorem kernel_lp_posPart_le_of_half_mass
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hhalf : 1 / 2 ≤ (conjugateKernelMeasure g K t x s).real {y | h y ≤ 0})
    {p : ℝ} (hp : 1 < p) :
    lpNorm (fun y => max (h y) 0) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      p * Real.sqrt (Real.pi * (t - s)) *
        lpNorm ({y | 0 < h y}.indicator (fun y => Real.sqrt ((g s).inner y
          (gradientFun (g s) h y) (gradientFun (g s) h y))))
          (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let w : M → ℝ := fun y => max (h y) 0
  let u : M → ℝ := fun y => (w y) ^ p
  let N : M → ℝ := fun y =>
    Real.sqrt ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
  let G : M → ℝ := {y | 0 < h y}.indicator N
  have hp0 : 0 < p := by linarith
  have hw0 (y : M) : 0 ≤ w y := le_max_right _ _
  have hwc : Continuous w := hh.continuous.max continuous_const
  have hwm : MemLp w (ENNReal.ofReal p) μ := hwc.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hu : ContMDiff I 𝓘(ℝ) 1 u := contMDiff_posPart_rpow hh hp
  have hui : Integrable u μ := hu.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hG0 (y : M) : 0 ≤ G y := Set.indicator_nonneg (fun y _ => Real.sqrt_nonneg _) y
  have hGm : MemLp G (ENNReal.ofReal p) μ :=
    (memLp_gradient_norm_of_contMDiff (g s) hh hac _).indicator
      (measurableSet_lt measurable_const hh.continuous.measurable)
  have hzero : (∫ y, u y ∂μ) ≤ ∫ y, |u y - ∫ z, u z ∂μ| ∂μ :=
    integral_le_centered_abs_of_zero_on_half hui
      (fun y => Real.rpow_nonneg (hw0 y) p)
      (measurableSet_le hh.continuous.measurable measurable_const) hhalf
      (fun y hy => by simp [u, w, max_eq_right (show h y ≤ 0 from hy), Real.zero_rpow hp0.ne'])
  have hb := integral_abs_sub_integral_conjugateKernel_le_gradient
    hK hg has hst htb hu hSR x
  have hgrad (y : M) :
      Real.sqrt ((g s).inner y (gradientFun (g s) u y) (gradientFun (g s) u y)) =
        p * (w y) ^ (p - 1) * G y :=
    gradient_norm_posPart_rpow (g s) (hh.mdifferentiable (by norm_num) y) hp
  simp_rw [hgrad] at hb
  have hid : (∫ y, p * (w y) ^ (p - 1) * G y ∂μ) =
      p * (∫ y, (w y) ^ (p - 1) * G y ∂μ) := by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [hid] at hb
  have hholder := integral_rpow_mul_le_lpNorm hp hw0 hG0 hwm hGm
  let W := lpNorm w (ENNReal.ofReal p) μ
  let D := lpNorm G (ENNReal.ofReal p) μ
  have hbound : W ^ p ≤ p * Real.sqrt (Real.pi * (t - s)) * W ^ (p - 1) * D := by
    have hmul := mul_le_mul_of_nonneg_left hholder
      (show 0 ≤ Real.sqrt (Real.pi * (t - s)) * p by positivity)
    have he := lpNorm_rpow_eq_integral_of_nonneg hwm.aestronglyMeasurable hw0 hp0
    change W ^ p = ∫ y, u y ∂μ at he
    rw [he]
    apply (hzero.trans hb).trans
    convert hmul using 1 <;> ring
  change W ≤ p * Real.sqrt (Real.pi * (t - s)) * D
  by_cases hW : W = 0
  · rw [hW]
    exact mul_nonneg (mul_nonneg hp0.le (Real.sqrt_nonneg _)) lpNorm_nonneg
  · have hWp : 0 < W := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hW)
    have he : W ^ p = W ^ (p - 1) * W := by
      calc
        _ = W ^ ((p - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hWp, Real.rpow_one]
    rw [he] at hbound
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hWp (p - 1))).mp
    convert hbound using 1
    ring
end
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- For any median, the C1 Lp estimate has coefficient p*sqrt(pi*tau).
This auxiliary estimate holds at every real p>1 and requires no atomlessness. -/
theorem kernel_lp_poincare_median
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {m : ℝ} (hm : IsMedian (conjugateKernelMeasure g K t x s) h m)
    {p : ℝ} (hp : 1 < p) :
    lpNorm (fun y => h y - m) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      p * Real.sqrt (Real.pi * (t - s)) *
        lpNorm (fun y => Real.sqrt ((g s).inner y
          (gradientFun (g s) h y) (gradientFun (g s) h y)))
          (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let f : M → ℝ := fun y => h y - m
  have hf : ContMDiff I 𝓘(ℝ) 1 f := hh.sub contMDiff_const
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y
    (gradientFun (g s) f y) (gradientFun (g s) f y))
  have hn : MemLp N (ENNReal.ofReal p) μ :=
    memLp_gradient_norm_of_contMDiff (g s) hf hac _
  have hfm : MemLp f (ENNReal.ofReal p) μ :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hplus : 1 / 2 ≤ μ.real {y | f y ≤ 0} := by
    simpa only [f, sub_nonpos] using hm.1
  have hminus : 1 / 2 ≤ μ.real {y | -f y ≤ 0} := by
    simpa only [f, neg_nonpos, sub_nonneg] using hm.2
  have hpbound := kernel_lp_posPart_le_of_half_mass hK hg has hst htb f hf hSR x hplus hp
  have hmbound := kernel_lp_posPart_le_of_half_mass hK hg has hst htb
    (fun y => -f y) hf.neg hSR x hminus hp
  have hNneg (y : M) :
      Real.sqrt ((g s).inner y (gradientFun (g s) (fun z => -f z) y)
        (gradientFun (g s) (fun z => -f z) y)) = N y := by
    change Real.sqrt ((g s).inner y (gradientFun (g s) (-f) y)
      (gradientFun (g s) (-f) y)) = N y
    rw [gradientFun_neg (g s) (hf.mdifferentiable (by norm_num) y),
      ← neg_one_smul ℝ (gradientFun (g s) f y), Geometry.Riemannian.sqrt_inner_smul]
    simp [N]
  simp_rw [hNneg, neg_pos] at hmbound
  have hout := lpNorm_le_of_posPart_bounds hf.continuous.measurable
    (show 0 < p by linarith) hfm hn (fun y => Real.sqrt_nonneg _)
    (show 0 ≤ p * Real.sqrt (Real.pi * (t - s)) by positivity) hpbound hmbound
  have hgrad (y : M) : gradientFun (g s) f y = gradientFun (g s) h y := by
    dsimp only [f]
    rw [gradientFun_sub (g s) (hh.mdifferentiable (by norm_num) y) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  dsimp only [N] at hout
  simp_rw [hgrad] at hout
  exact hout
end
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The median proof gives a C1 mean-zero bound at every real exponent p>1.
For 1<p<2 this is the explicit coefficient used in the blueprint. -/
theorem kernel_lp_poincare_of_one_lt_of_mean_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : 1 < p) :
    lpNorm h (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      (p + 1) * Real.sqrt (Real.pi * (t - s)) *
        lpNorm (fun y => Real.sqrt ((g s).inner y
          (gradientFun (g s) h y) (gradientFun (g s) h y)))
          (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y
    (gradientFun (g s) h y) (gradientFun (g s) h y))
  have hN0 (y : M) : 0 ≤ N y := Real.sqrt_nonneg _
  have hn : MemLp N (ENNReal.ofReal p) μ :=
    memLp_gradient_norm_of_contMDiff (g s) hh hac _
  have hhi : Integrable h μ :=
    hh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨L, hL⟩ := isCompact_univ.bddBelow_image hh.continuous.continuousOn
  obtain ⟨U, hU⟩ := isCompact_univ.bddAbove_image hh.continuous.continuousOn
  obtain ⟨m, _, hm⟩ := exists_isMedian_of_bounded (μ := μ) hh.continuous.measurable
    (fun y => hL (mem_image_of_mem h (mem_univ y)))
    (fun y => hU (mem_image_of_mem h (mem_univ y)))
  have hmed := kernel_lp_poincare_median hK hg has hst htb h hh hSR x hm hp
  have hm0 := hm.abs_sub_integral_le hh.continuous.measurable hhi
  change |m - ∫ y, h y ∂μ| ≤ _ at hm0
  rw [hmean, sub_zero] at hm0
  have hL1 := integral_abs_sub_integral_conjugateKernel_le_gradient hK hg has hst htb hh hSR x
  change (∫ y, |h y - ∫ z, h z ∂μ| ∂μ) ≤
    Real.sqrt (Real.pi * (t - s)) * ∫ y, N y ∂μ at hL1
  rw [hmean] at hL1
  have hpn : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hnorm : (∫ y, N y ∂μ) ≤ lpNorm N (ENNReal.ofReal p) μ := by
    have ho := lpNorm_mono_exponent_of_memLp hn hpn
    rw [lpNorm_one_eq_integral_norm hn.aestronglyMeasurable] at ho
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hN0 _)] using ho
  have hmb : |m| ≤ Real.sqrt (Real.pi * (t - s)) * lpNorm N (ENNReal.ofReal p) μ :=
    (hm0.trans hL1).trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
  have hfm : MemLp (fun y => h y - m) (ENNReal.ofReal p) μ :=
    (hh.continuous.sub continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htri := lpNorm_add_le (g := fun _ : M => m) hfm hpn
  change lpNorm (fun y => h y - m + m) (ENNReal.ofReal p) μ ≤ _ at htri
  simp only [sub_add_cancel] at htri
  rw [lpNorm_const (by positivity : ENNReal.ofReal p ≠ 0)
    (IsProbabilityMeasure.ne_zero μ), probReal_univ, Real.one_rpow, mul_one,
    Real.norm_eq_abs] at htri
  change lpNorm h (ENNReal.ofReal p) μ ≤
    (p + 1) * Real.sqrt (Real.pi * (t - s)) * lpNorm N (ENNReal.ofReal p) μ
  exact htri.trans ((add_le_add hmed hmb).trans_eq (by ring))
end
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
theorem kernel_lp_poincare_of_one_lt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 1 < p) :
    lpNorm (fun y => h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s)
        (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      (p + 1) * Real.sqrt (Real.pi * (t - s)) *
        lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let m := ∫ z, h z ∂μ
  have hc : ContMDiff I 𝓘(ℝ) 1 (fun y => h y - m) := hh.sub contMDiff_const
  have hzero : ∫ y, h y - m ∂μ = 0 := by
    rw [integral_sub (hh.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [m]
  have he (y : M) : gradientFun (g s) (fun z => h z - m) y = gradientFun (g s) h y := by
    rw [gradientFun_sub (g s) (hh.mdifferentiable (by norm_num) y) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  have hb := kernel_lp_poincare_of_one_lt_of_mean_zero hK hg has hst htb
    (fun y => h y - m) hc hSR x hzero hp
  simp_rw [he] at hb
  exact hb
end
end RicciFlow.Analysis.Heat.Evolving
