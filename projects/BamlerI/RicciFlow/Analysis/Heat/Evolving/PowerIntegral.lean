/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.Power
import RicciFlow.Analysis.Manifold.PositivePowers
/-!
# Actual varying-exponent conjugate-kernel integrals

The moving integral derivative is derived from the same kernel, actual heat
equation and actual real-power differential identities. Existence is separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Differentiation of the actual varying - exponent power integral under the same kernel. -/
theorem conjugateKernel_power_integral_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hpos : ∀ q ∈ Ioo s t, ∀ y, 0 < u q y)
    (hheat : ∀ y, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p (Ioo s t)) {p' : ℝ}
    (hpd : HasDerivAt p p' r) (hpr : p r ≠ 0) (x : M) :
    HasDerivAt (fun q => ∫ y, (u q y) ^ (p q) ∂conjugateKernelMeasure g K t x q)
      (p' / (p r) * (∫ y, (u r y) ^ (p r) * Real.log ((u r y) ^ (p r))
        ∂conjugateKernelMeasure g K t x r) -
       (p r - 1) / (p r) * (∫ y, (g r).inner y
         (gradientFun (g r) (fun z => (u r z) ^ (p r)) y)
         (gradientFun (g r) (fun z => (u r z) ^ (p r)) y) / (u r y) ^ (p r)
           ∂conjugateKernelMeasure g K t x r)) r := by
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
  have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩))
  have hpow := contMDiffOn_variable_rpow hu hp hpos
  have hsliceP : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (u r y) ^ (p r)) :=
    contMDiffOn_univ.mp (hpow.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩))
  have hPpos (y : M) : 0 < (u r y) ^ (p r) := Real.rpow_pos_of_pos (hpos r hr y) _
  have hL : Integrable (fun y => (u r y) ^ (p r) * Real.log ((u r y) ^ (p r)))
      (conjugateKernelMeasure g K t x r) :=
    (hsliceP.continuous.mul
      (hsliceP.continuous.log (fun y => (hPpos y).ne'))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun y => (g r).inner y
      (gradientFun (g r) (fun z => (u r z) ^ (p r)) y)
      (gradientFun (g r) (fun z => (u r z) ^ (p r)) y) / (u r y) ^ (p r))
      (conjugateKernelMeasure g K t x r) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have hG := gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun z hz => ⟨⟨has.trans hz.1.1.le,hz.1.2.le.trans htb⟩,hz.2⟩))
      (fun q y => (u q y) ^ (p q)) hpow
    exact (hG.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hr,mem_univ y⟩)).div hsliceP.continuous (fun y => (hPpos y).ne')
  have hd := kernelEvolution_moving_hasDerivAt hK hg has htb hr
    (fun q y => (u q y) ^ (p q)) hpow x
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb] at hd
  have he : (∫ y, deriv (fun q => (u q y) ^ (p q)) r -
      laplacian (LeviCivita (g r)) (g r) (fun y => (u r y) ^ (p r)) y
        ∂conjugateKernelMeasure g K t x r) =
      p' / (p r) * (∫ y, (u r y) ^ (p r) * Real.log ((u r y) ^ (p r))
        ∂conjugateKernelMeasure g K t x r) -
       (p r - 1) / (p r) * (∫ y, (g r).inner y
         (gradientFun (g r) (fun z => (u r z) ^ (p r)) y)
         (gradientFun (g r) (fun z => (u r z) ^ (p r)) y) / (u r y) ^ (p r)
           ∂conjugateKernelMeasure g K t x r) := by
    simp_rw [heat_variable_rpow_operator (g r) (hslice.of_le (by simp))
      (hpos r hr _) hpr hpd (hheat _)]
    rw [integral_sub (hL.const_mul _) (hJ.const_mul _),integral_const_mul,integral_const_mul]
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  exact (hK.kernelEvolution_eq_integral (has.trans hq.1.le) hq.2.le htb x _).symm
end RicciFlow.Analysis.Heat.Evolving
