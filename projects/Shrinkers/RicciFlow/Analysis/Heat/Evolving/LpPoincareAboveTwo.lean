/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C1PowerEntropy
import RicciFlow.Analysis.Heat.Evolving.C1Poincare
import RicciFlow.Geometry.Operator.Gradient.RegularizedAbs
import RicciFlow.MeasureTheory.Information.PowerEntropyBound

/-! # Dimension-free C1 Poincare inequalities above exponent two

The p >= 2 branch of EntropyRevision Theorem lp-poincare, corresponding to
Bamler arXiv:2008.07093v3 Theorem 11.1. The same supplied K remains explicit.
This module makes no kernel-existence or higher-exponent optimality claim. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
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
/-- Mean-zero C1 data satisfy the dimension-free bound at every real exponent p >= 2. -/
theorem kernel_lp_poincare_ge_two_of_mean_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : 2 ≤ p) :
    lpNorm h (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      Real.sqrt (2 * (p - 1)) * Real.sqrt (t - s) *
        lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let N : (M → ℝ) → M → ℝ := fun f y =>
    Real.sqrt ((g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y))
  have hm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) (r : ENNReal) : MemLp (N f) r μ :=
    memLp_gradient_norm_of_contMDiff (g s) hf hac r
  have hM : MemLp h 2 μ := hh.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let A := lpNorm (N h) (ENNReal.ofReal p) μ
  have hA : 0 ≤ A := lpNorm_nonneg
  have hmono {q : ℝ} (hq : q ≤ p) : lpNorm (N h) (ENNReal.ofReal q) μ ≤ A :=
    lpNorm_mono_exponent_of_memLp (hm h hh _) (ENNReal.ofReal_le_ofReal hq)
  have hbase : (∫ y, (h y) ^ 2 ∂μ) ≤ 2 * (t - s) * A ^ 2 := by
    have hb := (kernelEvolution_two_poincare_of_contMDiff_one hK hg has hst htb h hh hSR x).2
    rw [variance_eq_sub hM, hmean] at hb
    have hid : (∫ y, (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y) ∂μ) =
        (lpNorm (N h) 2 μ) ^ 2 := by
      rw [lpNorm_two_sq_eq_integral_sq (hm h hh 2).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (fun y =>
        (Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)).symm))
    have hnorm : lpNorm (N h) 2 μ ≤ A := by
      simpa only [ENNReal.ofReal_ofNat] using hmono hp
    have hs := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hnorm
    rw [hid] at hb
    simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      (lpNorm h (ENNReal.ofReal p) μ) ^ 2 ≤ 2 * (p - 1) * (t - s) * A ^ 2 + δ ^ 2 := by
    let f : M → ℝ := fun y => Real.sqrt ((h y) ^ 2 + δ ^ 2)
    have hf : ContMDiff I 𝓘(ℝ) 1 f := contMDiff_sqrt_sq_add_sq hh hδ
    have hfpos (y : M) : 0 < f y := Real.sqrt_pos.2 (by positivity)
    have hineq := lpNorm_sq_sub_le_of_power_entropy_bound (μ := μ) hf.continuous hfpos hp
      (C := (t - s) * A ^ 2) (fun q hq => by
        have hb := kernelEvolution_power_entropy_of_pos_contMDiff_one hK hg has hst htb
          f hf hfpos hSR x q
        have hid (y : M) : (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y) =
            (N f y) ^ 2 := (Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)).symm
        simp_rw [hid] at hb
        have hholder := integral_rpow_mul_sq_le_lpNorm hf.continuous hfpos
          (fun y => Real.sqrt_nonneg _) hq.1 (hm f hf (ENNReal.ofReal q))
        have hpoint (y : M) : ‖N f y‖ ≤ N h y := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact gradient_norm_sqrt_sq_add_sq_le (g s) (hh.mdifferentiable (by norm_num) y) hδ
        have hn : lpNorm (N f) (ENNReal.ofReal q) μ ≤ A :=
          (lpNorm_mono_real (hm h hh _) hpoint).trans (hmono hq.2.le)
        have hn2 := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hn
        have hmul := mul_le_mul_of_nonneg_left hn2
          (Real.rpow_nonneg (show 0 ≤ lpNorm f (ENNReal.ofReal q) μ from lpNorm_nonneg) (q - 2))
        have hout := hb.trans (mul_le_mul_of_nonneg_left (hholder.trans hmul) (by positivity))
        convert hout using 1
        ring)
    have hid : (lpNorm f 2 μ) ^ 2 = (∫ y, (h y) ^ 2 ∂μ) + δ ^ 2 := by
      rw [lpNorm_two_sq_eq_integral_sq hf.continuous.aestronglyMeasurable]
      dsimp only [f]
      simp_rw [Real.sq_sqrt (show 0 ≤ (h _) ^ 2 + δ ^ 2 by positivity)]
      rw [integral_add hM.integrable_sq (integrable_const _), integral_const, probReal_univ,
        one_smul]
    have hnorm : lpNorm h (ENNReal.ofReal p) μ ≤ lpNorm f (ENNReal.ofReal p) μ := by
      apply lpNorm_mono_real (hf.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      intro y
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hs := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hnorm
    rw [hid] at hineq
    nlinarith
  have hsq : (lpNorm h (ENNReal.ofReal p) μ) ^ 2 ≤ 2 * (p - 1) * (t - s) * A ^ 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hh := hdelta (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    rwa [Real.sq_sqrt hε.le] at hh
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  have h1 := Real.sq_sqrt (show 0 ≤ 2 * (p - 1) by linarith)
  have h2 := Real.sq_sqrt (sub_pos.mpr hst).le
  simpa only [mul_pow, h1, h2] using hsq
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
/-- The centered C1 bound at every real exponent p >= 2, for the same supplied kernel. -/
theorem kernel_lp_poincare_ge_two
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 2 ≤ p) :
    lpNorm (fun y => h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s)
        (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      Real.sqrt (2 * (p - 1)) * Real.sqrt (t - s) *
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
  have hb := kernel_lp_poincare_ge_two_of_mean_zero hK hg has hst htb
    (fun y => h y - m) hc hSR x hzero hp
  simp_rw [he] at hb
  exact hb
end
end RicciFlow.Analysis.Heat.Evolving
