/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedKernel
import RicciFlow.Analysis.Heat.Evolving.HodgeKernelIntegral
import RicciFlow.Geometry.Metric.CovectorExpansion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The normalized actual kernel represents the full propagated covector
as a Bochner expectation under the conjugate heat probability measure. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (x : M) : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedAddCommGroup 1 x
private local instance (x : M) : NormedSpace ℝ (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedSpace 1 x

private local instance (x : M) : TopologicalSpace (Tensor0SSpace 1 I x) :=
  (tensor0SSpaceNormedAddCommGroup 1 x).toUniformSpace.toTopologicalSpace

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

include hK in
private theorem kernel_density_cancellation (x y : M) (a : Tensor0SSpace 1 I y) :
    (ENNReal.ofReal (K x t y s)).toReal •
      oneFormHeatNormalizedKernel g hst hg hflow K x y a =
        oneFormHeatKernel g hst hg hflow x y a := by
  change (ENNReal.ofReal (K x t y s)).toReal •
    ((K x t y s)⁻¹ • oneFormHeatKernel g hst hg hflow x y a) = _
  rw [ENNReal.toReal_ofReal (hK.positive s t le_rfl hst le_rfl x y).le,
    smul_smul, mul_inv_cancel₀ (hK.positive s t le_rfl hst le_rfl x y).ne', one_smul]

include hK in
/-- The actual normalized kernel applied to smooth data is Bochner
integrable for the actual conjugate probability measure. -/
theorem oneFormHeatNormalizedKernel_integrand_integrable (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    Integrable (fun y => oneFormHeatNormalizedKernel g hst hg hflow K x y (η y))
      (conjugateKernelMeasure g K t x s) := by
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst,
    integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal (by simp)]
  simp only [kernel_density_cancellation g hst hg hflow hK]
  exact oneFormHeatKernel_integrand_integrable g hst hg hflow x η

include hK in
/-- Normalization changes the initial-volume kernel integral into the
Bochner expectation of P applied to the same smooth one-form datum. -/
theorem oneFormHeatNormalizedKernel_integral (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, oneFormHeatNormalizedKernel g hst hg hflow K x y (η y)
      ∂conjugateKernelMeasure g K t x s) = oneFormHeatMap g hst hg hflow η x := by
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  simp only [kernel_density_cancellation g hst hg hflow hK]
  exact oneFormHeatKernel_integral g hst hg hflow x η

end RicciFlow.Analysis.Heat.Evolving
