/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
import DifferentialGeometry.Analysis.Calculus.Trace


/-!
# Intrinsic Euclidean divergence is the ordinary derivative trace

The arbitrary model basis need not be orthonormal. Its constant metric density
has zero derivative, and the sum of diagonal coordinate derivatives is the
basis-independent trace.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.DivergenceTheorem
open Integral.Measure Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Euclidean intrinsic divergence is the trace of the ordinary derivative. -/
theorem divergenceG_euclidean_eq_trace_fderiv
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) (x : E) :
    divergenceG (euclideanMetric (E := E)) X x =
      LinearMap.trace ℝ E (fderiv ℝ (fun z => X z) x).toLinearMap := by
  have hX : ContDiff ℝ ∞ (fun z => X z) :=
    contMDiff_iff_contDiff.mp
      ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp X.contMDiff)
  have hρ : chartDensityOnE (euclideanMetric (E := E)) x = fun _ : E =>
      Real.sqrt (Matrix.of fun i j =>
        inner ℝ (chartModelBasis E i) (chartModelBasis E j)).det := by
    funext z
    exact chartDensity_euclideanMetric x _
  have hc (i : Fin (Module.finrank ℝ E)) :
      chartCoeffOnE x X i = fun z => (chartModelBasis E).repr (X z) i := by
    funext z
    simp only [chartCoeffOnE, chartCoeff_def, extChartAt_modelWithCornersSelf,
      PartialEquiv.refl_symm, trivializationAt_model_space_apply]
    rfl
  rw [divergence_g_chart_product, hρ]
  simp only [partialDeriv, fderiv_const_apply, zero_apply, mul_zero,
    Finset.sum_const_zero, zero_div, add_zero]
  simp_rw [hc]
  rw [extChartAt_modelWithCornersSelf]
  exact (Analysis.trace_fderiv_eq_sum (chartModelBasis E)
    (hX.differentiable (by simp) x)).symm

end DifferentialGeometry.Integral.DivergenceTheorem
end
