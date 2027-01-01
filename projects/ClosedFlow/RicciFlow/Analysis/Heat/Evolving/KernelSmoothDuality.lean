/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.AdjointPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth-test Duhamel identity with physical endpoints

The test is smooth only in the open time interval and continuous on its
closure. Integrability of the actual residual expectation is explicit. The
terminal value is supplied by the same kernel's Dirac law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiate the genuine conjugate expectation of an interior smooth test. -/
theorem IsEvolvingHeatKernel.conjugate_smooth_integral_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (x : M) :
    HasDerivAt (fun q => ∫ y, u q y ∂conjugateKernelMeasure g K t x q)
      (∫ y, deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r) r := by
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => K x t p.2 p.1) (Ioo s t ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)
  have h := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    hu hv (fun y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb x y)
  have he (q : ℝ) (hq : q ∈ Ioo s t) (φ : M → ℝ) :
      (∫ y, φ y ∂conjugateKernelMeasure g K t x q) =
        ∫ y, φ y * K x t y q ∂riemannianMeasureFamily g q := by
    rw [← hK.kernelEvolution_eq_integral (has.trans hq.1.le) hq.2.le htb,
      kernelEvolution, ite_eq_right hq.2.ne']
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [he r hr]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  exact he q hq (u q)

/-- Exact Duhamel identity for an actual smooth test. No regularity of its
two-sided derivative at either boundary time is assumed. -/
theorem IsEvolvingHeatKernel.conjugate_smooth_terminal_expectation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ)) (x : M)
    (hint : IntervalIntegrable (fun r => ∫ y, deriv (fun q => u q y) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r)
      volume s t) :
    u t x - ∫ y, u s y ∂conjugateKernelMeasure g K t x s =
      ∫ r in s..t, ∫ y, deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r := by
  have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (J := Icc s t) (fun r hr => ⟨has.trans hr.1, hr.2⟩) u huc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hc
    (fun r hr => hK.conjugate_smooth_integral_hasDerivAt hg has htb hr hu x) hint
  rw [conjugateKernelMeasure_self, integral_dirac] at h
  exact h.symm

end RicciFlow.Analysis.Heat.Evolving
