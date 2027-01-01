/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LpPoincareContinuous
import RicciFlow.Analysis.Heat.Evolving.ZeroDimensionalMeasure

/-!
# Continuous-coefficient Poincare inequalities in every dimension

Both C1 forms of corrected Bamler I Theorem11.1 use the existing continuous
coefficient, unchanged sharp endpoints, and the same actual conjugate measure.
Dimension zero uses its actual Dirac law and vanishing tangent vectors; the
positive-dimensional proof is reused unchanged. The raw Ricci-flow receiver
constructs one original-interval kernel before all source and terminal times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal ContDiff Manifold

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The corrected absolute-mean C1 inequality in every finite dimension,
with the same geometry-independent continuous coefficient as the positive branch.
No connectedness hypothesis is added to the supplied-kernel contract. -/
theorem kernel_lp_poincare_power_continuous_all_dimensions
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 1 ≤ p) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      poincareLpContinuousConstant p * ((t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) +
        |∫ y, h y ∂conjugateKernelMeasure g K t x s| ^ p) := by
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hgrad : gradientFun (g s) h x = 0 := Subsingleton.elim (α := E) _ _
    have hμ := conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero hK hn has hst.le htb x
    simp only [hμ, integral_dirac, hgrad, map_zero, Real.sqrt_zero,
      Real.zero_rpow (show p ≠ 0 by linarith), mul_zero, zero_add]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_lt_poincareLpContinuousConstant hp).le (Real.rpow_nonneg (abs_nonneg (h x)) p)
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact kernel_lp_poincare_power_continuous hK hg has hst htb h hh hSR x hp

/-- The mean-zero C1 inequality in every finite dimension has exactly the
same coefficient and original conjugate measure. -/
theorem kernel_lp_poincare_power_continuous_of_mean_zero_all_dimensions
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      poincareLpContinuousConstant p * (t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) := by
  have hb := kernel_lp_poincare_power_continuous_all_dimensions hK hg has hst htb h hh hSR x hp
  simpa only [hmean, abs_zero, Real.zero_rpow (show p ≠ 0 by linarith),
    add_zero, mul_assoc] using hb

/-- Raw actual Ricci geometry constructs one full original-interval kernel
before all admitted time pairs, poles, signed C1 data and exponents. Both
source inequalities retain the same continuous coefficient in every dimension. -/
theorem ricciFlow_lp_poincare_power_continuous_all_dimensions [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernelOn g J K ∧
    ∀ (s t : ℝ), s < t → Icc s t ⊆ J →
    ∀ (h : M → ℝ), ContMDiff I 𝓘(ℝ) 1 h → ∀ (x : M) (p : ℝ), 1 ≤ p →
      (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
        poincareLpContinuousConstant p * ((t - s) ^ (p / 2) *
          (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
            (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) +
          |∫ y, h y ∂conjugateKernelMeasure g K t x s| ^ p) ∧
      ((∫ y, h y ∂conjugateKernelMeasure g K t x s) = 0 →
        (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
          poincareLpContinuousConstant p * (t - s) ^ (p / 2) *
            (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
              (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s)) := by
  obtain ⟨K, hK⟩ : ∃ K : KernelFunction M, IsEvolvingHeatKernelOn g J K := by
    by_cases hn : Module.finrank ℝ E = 0
    · exact ⟨_, isEvolvingHeatKernelOn_one_of_finrank_eq_zero g hn J⟩
    · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
      exact ⟨intervalHeatKernel g hJ hflow.metric_local_extension,
        isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension⟩
  refine ⟨K, hK, ?_⟩
  intro s t hst hwindow h hh x p hp
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hSR : ∀ z ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z := by
    intro z hz y V
    have hd := (hflow.equation z (hwindow ⟨hz.1.le, hz.2.le⟩) y V V).mono hwindow
    exact le_of_eq (hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv.symm
  exact ⟨kernel_lp_poincare_power_continuous_all_dimensions hk hg le_rfl hst le_rfl h hh hSR x hp,
    fun hmean => kernel_lp_poincare_power_continuous_of_mean_zero_all_dimensions
      hk hg le_rfl hst le_rfl h hh hSR x hmean hp⟩

end RicciFlow.Analysis.Heat.Evolving
