/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianNoiseEnergy
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureBound
import RicciFlow.Analysis.Sobolev.WeightedL2Approximation
import RicciFlow.MeasureTheory.Integral.PowerHolder

/-!
# The continuous lower Poincare coefficient at C1 regularity

The smooth Gaussian transfer extends to the source's C1 data through two-error
weighted approximation. Both the function and its intrinsic gradient are
approximated under the same original conjugate-kernel measure. The coefficient
is unchanged, including the endpoints one and two.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Gaussian

namespace RicciFlow.Analysis.Heat.Evolving

private lemma tendsto_lpNorm_of_sub
    {X A : Type*} [MeasurableSpace X] {μ : Measure X} {q : ENNReal}
    {F : A → X → ℝ} {f : X → ℝ} {l : Filter A}
    (hq : 1 ≤ q) (hF : ∀ i, MemLp (F i) q μ) (hf : MemLp f q μ)
    (he : Tendsto (fun i => lpNorm (fun x => F i x - f x) q μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (F i) q μ) l (𝓝 (lpNorm f q μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ he
  apply Eventually.of_forall
  intro i
  rw [Real.norm_eq_abs]
  have hupper := lpNorm_le_lpNorm_add_lpNorm_sub' (f := F i) hf hq
  have hlower := lpNorm_le_lpNorm_add_lpNorm_sub (f := f) (hF i) hq
  simp only [Pi.sub_def] at hupper hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The lower-exponent source inequality for C1 data, with the continuous
Gaussian coefficient and the absolute value of the signed mean. -/
theorem kernel_lp_poincare_power_le_two
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      gaussianPrimitiveLowerCoefficient p * ((t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) +
        |∫ y, h y ∂conjugateKernelMeasure g K t x s| ^ p) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let N : (M → ℝ) → M → ℝ := fun f y =>
    Real.sqrt ((g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y))
  have hmem (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) (q : ENNReal) :
      MemLp (N f) q μ := memLp_gradient_norm_of_contMDiff (g s) hf hac q
  have hvMem (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) (q : ENNReal) : MemLp f q μ :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hex (n : ℕ) := exists_contMDiff_eLpNorm_errors_le (g s) hh
    ENNReal.ofReal_ne_top hdom (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose φ hφ hv he using hex
  have hφ1 (n : ℕ) : ContMDiff I 𝓘(ℝ) 1 (φ n) := (hφ n).of_le (by simp)
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hq1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.1
  have hq2 : ENNReal.ofReal p ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.2
  have hvalue2 (n : ℕ) : lpNorm (fun y => φ n y - h y) 2 μ ≤ 1 / ((n : ℝ) + 1) := by
    have hb := (memLp_lpNorm_le_of_eLpNorm_le (by positivity) (hv n)).2
    have hc : lpNorm (fun y => φ n y - h y) 2 μ =
        lpNorm (fun y => h y - φ n y) 2 μ := by
      simpa only [Pi.sub_def] using lpNorm_sub_comm (φ n) h 2 μ
    exact hc.le.trans hb
  have hvalue (n : ℕ) : lpNorm (fun y => φ n y - h y) (ENNReal.ofReal p) μ ≤
      1 / ((n : ℝ) + 1) :=
    (lpNorm_mono_exponent_of_memLp ((hvMem (φ n) (hφ1 n) 2).sub (hvMem h hh 2))
      hq2).trans (hvalue2 n)
  have hgrad (n : ℕ) : lpNorm (fun y => N (φ n) y - N h y) (ENNReal.ofReal p) μ ≤
      1 / ((n : ℝ) + 1) := by
    have herror := (memLp_lpNorm_le_of_eLpNorm_le (by positivity) (he n)).2
    have hmono := lpNorm_mono_exponent_of_memLp
      (hmem (fun y => h y - φ n y) (hh.sub (hφ1 n)) 2) hq2
    have hpoint (y : M) : ‖N (φ n) y - N h y‖ ≤ N (fun z => h z - φ n z) y := by
      rw [Real.norm_eq_abs]
      have hf := (hφ1 n).mdifferentiable (by norm_num) y
      have hhh := hh.mdifferentiable (by norm_num) y
      have hu := gradient_norm_le_add_sub (g s) hf hhh
      rw [gradient_norm_sub_comm (g s) hf hhh] at hu
      have hl := gradient_norm_le_add_sub (g s) hhh hf
      change N (φ n) y ≤ N h y + N (fun z => h z - φ n z) y at hu
      change N h y ≤ N (φ n) y + N (fun z => h z - φ n z) y at hl
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ((lpNorm_mono_real
      (hmem (fun y => h y - φ n y) (hh.sub (hφ1 n)) _) hpoint).trans hmono).trans herror
  have hvalueLim : Tendsto (fun n => lpNorm (fun y => φ n y - h y)
      (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => lpNorm_nonneg))
      (Eventually.of_forall hvalue) tendsto_one_div_add_atTop_nhds_zero_nat
  have hgradLim : Tendsto (fun n => lpNorm (fun y => N (φ n) y - N h y)
      (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => lpNorm_nonneg))
      (Eventually.of_forall hgrad) tendsto_one_div_add_atTop_nhds_zero_nat
  have hnormLim := tendsto_lpNorm_of_sub hq1 (fun n => hvMem (φ n) (hφ1 n) _)
    (hvMem h hh _) hvalueLim
  have hnormGradLim := tendsto_lpNorm_of_sub hq1 (fun n => hmem (φ n) (hφ1 n) _)
    (hmem h hh _) hgradLim
  have hmeanLim := tendsto_integral_of_lpNorm_two_sub_tendsto_zero
    (fun n => hvMem (φ n) (hφ1 n) 2) (hvMem h hh 2)
    (squeeze_zero' (Eventually.of_forall (fun _ => lpNorm_nonneg))
      (Eventually.of_forall hvalue2) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hid (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) :
      (lpNorm f (ENNReal.ofReal p) μ) ^ p = ∫ y, |f y| ^ p ∂μ := by
    have hm := hvMem f hf (ENNReal.ofReal p)
    rw [← lpNorm_fun_abs hm.aestronglyMeasurable]
    exact lpNorm_rpow_eq_integral_of_nonneg
      (by simpa only [Real.norm_eq_abs] using hm.aestronglyMeasurable.norm)
      (fun y => abs_nonneg _) hp0
  have hidN (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) :
      (lpNorm (N f) (ENNReal.ofReal p) μ) ^ p = ∫ y, (N f y) ^ p ∂μ :=
    lpNorm_rpow_eq_integral_of_nonneg (hmem f hf (ENNReal.ofReal p)).aestronglyMeasurable
      (fun y => Real.sqrt_nonneg _) hp0
  have hvLim : Tendsto (fun n => ∫ y, |φ n y| ^ p ∂μ) atTop
      (𝓝 (∫ y, |h y| ^ p ∂μ)) := by
    simpa only [hid _ (hφ1 _), hid h hh] using hnormLim.rpow_const (Or.inr hp0.le)
  have hgLim : Tendsto (fun n => ∫ y, (N (φ n) y) ^ p ∂μ) atTop
      (𝓝 (∫ y, (N h y) ^ p ∂μ)) := by
    simpa only [hidN _ (hφ1 _), hidN h hh] using hnormGradLim.rpow_const (Or.inr hp0.le)
  have hbound (n : ℕ) : (∫ y, |φ n y| ^ p ∂μ) ≤
      gaussianPrimitiveLowerCoefficient p * ((t - s) ^ (p / 2) *
        (∫ y, (N (φ n) y) ^ p ∂μ) + |∫ y, φ n y ∂μ| ^ p) := by
    have hb := kernel_lp_poincare_power_le_two_smooth hK hg has hst htb (hφ n) hp hSR x
    have hpower (y : M) : (N (φ n) y) ^ p =
        ((g s).inner y (gradientFun (g s) (φ n) y) (gradientFun (g s) (φ n) y)) ^
          (p / 2) := by
      dsimp only [N]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (metric_inner_self_nonneg (g s) y _)]
      congr 1
      ring
    simpa only [hpower] using hb
  exact le_of_tendsto_of_tendsto hvLim
    (((hgLim.const_mul ((t - s) ^ (p / 2))).add
      (hmeanLim.abs.rpow_const (Or.inr hp0.le))).const_mul
        (gaussianPrimitiveLowerCoefficient p)) (Eventually.of_forall hbound)

/-- The mean-zero C1 form keeps exactly the same continuous coefficient. -/
theorem kernel_lp_poincare_power_le_two_of_mean_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      gaussianPrimitiveLowerCoefficient p * (t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) := by
  have hb := kernel_lp_poincare_power_le_two hK hg has hst htb h hh hSR x hp
  simpa only [hmean, abs_zero, Real.zero_rpow (show p ≠ 0 by linarith [hp.1]),
    add_zero, mul_assoc] using hb

end
end RicciFlow.Analysis.Heat.Evolving
