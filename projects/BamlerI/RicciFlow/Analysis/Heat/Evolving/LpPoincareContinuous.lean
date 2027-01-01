/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LpPoincareLowerContinuous
import RicciFlow.Analysis.Heat.Evolving.LpPoincareMean
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Poincare inequalities with one continuous coefficient

The two geometric C1 branches share their exact value at exponent two. Their
continuous join gives both forms of Bamler I Theorem 11.1 for the same actual
conjugate kernel, with the approved absolute value of the signed mean. The
coefficient is defined before any geometry and has values `sqrt pi` and `2`.
The canonical Ricci-flow theorem produces its kernel and analytic hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Gaussian

namespace RicciFlow.Analysis.Heat.Evolving

/-- One continuous powered Poincare coefficient with the source endpoint values. -/
def poincareLpContinuousConstant (p : ℝ) : ℝ :=
  if p ≤ 2 then gaussianPrimitiveLowerCoefficient p else poincareLpPowerConstantAboveTwo p

/-- The two genuine geometric branches agree at their common endpoint. -/
theorem continuous_poincareLpContinuousConstant : Continuous poincareLpContinuousConstant := by
  unfold poincareLpContinuousConstant
  apply continuous_if
  · intro p hp
    change p ∈ frontier (Iic (2 : ℝ)) at hp
    have hp2 : p = 2 := by simpa only [frontier_Iic, mem_singleton_iff] using hp
    subst p
    rw [gaussianPrimitiveLowerCoefficient_two, poincareLpPowerConstantAboveTwo_two]
  · exact continuous_gaussianPrimitiveLowerCoefficient.continuousOn
  · have he : {p : ℝ | ¬p ≤ 2} = Ioi 2 := by ext p; simp
    rw [he, closure_Ioi]
    exact continuousOn_poincareLpPowerConstantAboveTwo

@[simp] theorem poincareLpContinuousConstant_one :
    poincareLpContinuousConstant 1 = Real.sqrt Real.pi := by
  simp only [poincareLpContinuousConstant, show (1 : ℝ) ≤ 2 by norm_num,
    ite_true, gaussianPrimitiveLowerCoefficient_one]

@[simp] theorem poincareLpContinuousConstant_two : poincareLpContinuousConstant 2 = 2 := by
  simp only [poincareLpContinuousConstant, le_refl, ite_true, gaussianPrimitiveLowerCoefficient_two]

/-- The source convention `C(p)>1` holds for every permitted exponent. -/
theorem one_lt_poincareLpContinuousConstant {p : ℝ} (hp : 1 ≤ p) :
    1 < poincareLpContinuousConstant p := by
  by_cases hp2 : p ≤ 2
  · rw [poincareLpContinuousConstant, ite_eq_left hp2]
    rcases eq_or_lt_of_le hp2 with rfl | hp2'
    · rw [gaussianPrimitiveLowerCoefficient_two]
      norm_num
    · have hpi : 1 < Real.pi ^ (1 - p / 2) :=
        Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by linarith)
      have ht : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
      have hm := mul_le_mul_of_nonneg_left ht (le_trans zero_le_one hpi.le)
      unfold gaussianPrimitiveLowerCoefficient
      nlinarith
  · rw [poincareLpContinuousConstant, ite_eq_right hp2]
    exact one_lt_poincareLpPowerConstantAboveTwo (le_of_not_ge hp2)

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The uncentered C1 inequality for all exponents uses one continuous coefficient
and the original conjugate measure, with the corrected absolute-mean term. -/
theorem kernel_lp_poincare_power_continuous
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
  by_cases hp2 : p ≤ 2
  · rw [poincareLpContinuousConstant, ite_eq_left hp2]
    exact kernel_lp_poincare_power_le_two hK hg has hst htb h hh hSR x ⟨hp, hp2⟩
  · rw [poincareLpContinuousConstant, ite_eq_right hp2]
    exact kernel_lp_poincare_power_ge_two hK hg has hst htb h hh hSR x
      (le_of_not_ge hp2)

/-- The mean-zero source form has exactly the same coefficient. -/
theorem kernel_lp_poincare_power_continuous_of_mean_zero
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
  have hb := kernel_lp_poincare_power_continuous hK hg has hst htb h hh hSR x hp
  simpa only [hmean, abs_zero, Real.zero_rpow (show p ≠ 0 by linarith),
    add_zero, mul_assoc] using hb

/-- Both source inequalities for the same actual interval kernel, constructed
from raw Ricci-flow geometry on every admitted original closed time window. -/
theorem ricciFlow_lp_poincare_power_continuous [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    let K := intervalHeatKernel g hJ hflow.metric_local_extension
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
  dsimp only
  intro s t hst hwindow h hh x p hp
  let K := intervalHeatKernel g hJ hflow.metric_local_extension
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hSR : ∀ z ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z := by
    intro z hz y V
    have hd := (hflow.equation z (hwindow ⟨hz.1.le, hz.2.le⟩) y V V).mono hwindow
    exact le_of_eq (hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv.symm
  exact ⟨kernel_lp_poincare_power_continuous hk hg le_rfl hst le_rfl h hh hSR x hp,
    fun hmean => kernel_lp_poincare_power_continuous_of_mean_zero
      hk hg le_rfl hst le_rfl h hh hSR x hmean hp⟩

end
end RicciFlow.Analysis.Heat.Evolving
