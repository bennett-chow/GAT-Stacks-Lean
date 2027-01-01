/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LogSobolev
import RicciFlow.MeasureTheory.Information.EntropyPower
/-!
# Entropy cost of a logarithmic heat derivative

The same supplied kernel gives a normalized earlier density, its relative
entropy, and both sharp bounds using every real exponent p>1. Continuous
positive initial data suffice because derivatives occur at positive heat time.
This conditional statement does not construct an evolving heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The entropy cost of a terminal logarithmic derivative, with the normalized
initial density and actual Lp norm of every real exponent p>1. Continuous positive
initial data suffice; all derivative regularity is supplied at positive heat time. -/
theorem kernelEvolution_entropy_derivative
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφpos : ∀ y, 0 < φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {p : ℝ} (hp : 1 < p) (x : M) :
    let k := kernelEvolution g K s φ t x
    let ρ := fun y => φ y / k
    0 < k ∧ (∫ y, ρ y ∂conjugateKernelMeasure g K t x s) = 1 ∧
    ((t-s) * (g t).inner x
      (gradientFun (g t) (fun y => Real.log (kernelEvolution g K s φ t y)) x)
      (gradientFun (g t) (fun y => Real.log (kernelEvolution g K s φ t y)) x) ≤
        ∫ y, ρ y * Real.log (ρ y) ∂conjugateKernelMeasure g K t x s) ∧
    ((∫ y, ρ y * Real.log (ρ y) ∂conjugateKernelMeasure g K t x s) ≤
      p/(p-1) * Real.log (lpNorm φ (ENNReal.ofReal p)
        (conjugateKernelMeasure g K t x s) / k)) := by
  let k := kernelEvolution g K s φ t x
  let ρ := fun y => φ y / k
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hk : 0 < k := by
    apply hK.kernelEvolution_pos has hst htb φ hφ (fun y => (hφpos y).le)
    intro hz
    have h := hφpos x
    simp only [hz,Pi.zero_apply,lt_self_iff_false] at h
  have hm : (∫ y, φ y ∂μ) = k :=
    (hK.kernelEvolution_eq_integral has hst.le htb x φ).symm
  have hρ : Continuous ρ := hφ.div_const k
  have hρpos (y : M) : 0 < ρ y := div_pos (hφpos y) hk
  have hρm : (∫ y, ρ y ∂μ) = 1 := by
    rw [show ρ = (fun y => φ y/k) from rfl,integral_div,hm,div_self hk.ne']
  have he : (∫ y, ρ y * Real.log (ρ y) ∂μ) =
      ((∫ y, φ y * Real.log (φ y) ∂μ) - k * Real.log k) / k :=
    integral_normalized_mul_log φ hφ hφpos hk hm
  have hnorm : lpNorm ρ (ENNReal.ofReal p) μ = lpNorm φ (ENNReal.ofReal p) μ / k := by
    have hscale := lpNorm_const_smul k⁻¹ φ μ (p := ENNReal.ofReal p)
    have hfun : ρ = k⁻¹ • φ := by
      funext y
      simp only [ρ,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [hfun,hscale]
    simp only [NNReal.coe_mk,Real.nnnorm_of_nonneg (inv_nonneg.mpr hk.le)]
    ring
  refine ⟨hk,hρm,?_,?_⟩
  · have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s φ t) := by
      rw [← contMDiffOn_univ]
      exact (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).comp
        (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨⟨hst,htb⟩,mem_univ y⟩)
    have hgrad := norm_gradient_sq_div_eq_mul_log (g t)
      (hu.mdifferentiable (by simp) x) hk.ne'
    have hr := kernelEvolution_reverse_logSobolev hK hg has hst htb φ hφ
      (fun y => (hφpos y).le) hSR x
    rw [he]
    apply (le_div_iff₀ hk).mpr
    change (t-s) * _ ≤ _ at hr
    rw [hgrad] at hr
    change (t-s) * (k * _) ≤
      (∫ y, φ y * Real.log (φ y) ∂μ) -
        (∫ y, φ y ∂μ) * Real.log (∫ y, φ y ∂μ) at hr
    rw [hm] at hr
    nlinarith
  · have h := integral_mul_log_le_log_lpNorm ρ hρ hρpos hρm hp
    rw [hnorm] at h
    exact h
end RicciFlow.Analysis.Heat.Evolving
