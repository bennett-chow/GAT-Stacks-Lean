/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureBound
import RicciFlow.Analysis.Sobolev.WeightedL2Approximation
import RicciFlow.Probability.Variance.L2Continuity

/-! # Sharp quadratic Poincare for C1 data and the same supplied kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open ProbabilityTheory
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Both sharp kernel Poincare inequalities for C1 data, conditional on the same supplied kernel. -/
theorem kernelEvolution_two_poincare_of_contMDiff_one
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (2 * (t - s) * (g t).inner x (gradientFun (g t) (kernelEvolution g K s h t) x)
      (gradientFun (g t) (kernelEvolution g K s h t) x) ≤
      variance h (conjugateKernelMeasure g K t x s)) ∧
    (variance h (conjugateKernelMeasure g K t x s) ≤
      2 * (t - s) * (∫ y, (g s).inner y (gradientFun (g s) h y)
        (gradientFun (g s) h y) ∂conjugateKernelMeasure g K t x s)) := by
  refine ⟨kernelEvolution_reverse_poincare hK hg has hst htb h hh.continuous hSR x, ?_⟩
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  obtain ⟨φ, hφ, hlim, henergy⟩ :=
    exists_contMDiff_l2_energy_approximation (g s) hh ENNReal.ofReal_ne_top hdom
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
    (gradientFun (g s) h y))
  have hN : MemLp N 2 μ := memLp_gradient_norm_of_contMDiff (g s) hh
    (Measure.absolutelyContinuous_of_le_smul hdom) 2
  have hid : (lpNorm N 2 μ) ^ 2 =
      ∫ y, (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y) ∂μ := by
    rw [lpNorm_two_sq_eq_integral_sq hN.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    exact Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)
  have hv := tendsto_variance_of_lpNorm_two_sub_tendsto_zero
    (fun n => (hφ n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlim
  have hb (n : ℕ) : variance (φ n) μ ≤
      2 * (t - s) * (lpNorm N 2 μ + 1 / ((n : ℝ) + 1)) ^ 2 :=
    ((kernelEvolution_two_poincare hK hg has hst htb (φ n) (hφ n) hSR x).2).trans
      (mul_le_mul_of_nonneg_left (henergy n) (by positivity))
  have hu : Tendsto (fun n : ℕ => 2 * (t - s) * (lpNorm N 2 μ + 1 / ((n : ℝ) + 1)) ^ 2) atTop
      (𝓝 (2 * (t - s) * (lpNorm N 2 μ) ^ 2)) := by
    simpa using (((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => lpNorm N 2 μ) atTop (𝓝 _)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).pow 2).const_mul (2 * (t - s))
  have hout := le_of_tendsto_of_tendsto hv hu (Eventually.of_forall hb)
  rwa [hid] at hout
end
end RicciFlow.Analysis.Heat.Evolving
