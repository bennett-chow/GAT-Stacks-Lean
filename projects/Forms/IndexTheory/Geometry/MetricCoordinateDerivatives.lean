import DifferentialGeometry.Tensor.Coordinates.PartialDerivative
import IndexTheory.Geometry.MetricChartCoefficients
import IndexTheory.Analysis.MultilinearComponentDerivatives
import Mathlib.Data.Fin.VecNotation

/-! # Actual Euclidean metric coordinate derivatives -/
set_option autoImplicit false
noncomputable section
open Filter DifferentialGeometry Manifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Topology Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem partialDeriv_chartGramOnE_eq_coefficient_derivative
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (d i j : Fin (Module.finrank ℝ E)) :
    partialDeriv d (chartGramOnE g α i j) x =
      iteratedFDeriv ℝ 1 (metricCoefficientsOnOpen U g) x
        ![chartModelBasis E d] (chartModelBasis E i) (chartModelBasis E j) := by
  have h := chartGramOnE_eventuallyEq_metricCoefficientsOnOpen U g α x i j
  unfold partialDeriv
  rw [h.fderiv_eq]
  have hh := iteratedFDeriv_bilinear_apply_const
    ((contDiffAt_metricCoefficientsOnOpen U g x).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (chartModelBasis E i) (chartModelBasis E j) ![chartModelBasis E d]
  simpa only [iteratedFDeriv_one_apply,Matrix.cons_val_zero] using hh

theorem partialDeriv_partialDeriv_chartGramOnE_eq_coefficient_derivative
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (d e i j : Fin (Module.finrank ℝ E)) :
    partialDeriv d (partialDeriv e (chartGramOnE g α i j)) x =
      iteratedFDeriv ℝ 2 (metricCoefficientsOnOpen U g) x
        ![chartModelBasis E d,chartModelBasis E e] (chartModelBasis E i) (chartModelBasis E j) := by
  let f := fun y => metricCoefficientsOnOpen U g y (chartModelBasis E i) (chartModelBasis E j)
  have h := chartGramOnE_eventuallyEq_metricCoefficientsOnOpen U g α x i j
  have hh : partialDeriv e (chartGramOnE g α i j) =ᶠ[𝓝 (x : E)]
      fun y => fderiv ℝ f y (chartModelBasis E e) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun A => A (chartModelBasis E e)) hy
  change fderiv ℝ (partialDeriv e (chartGramOnE g α i j)) (x : E)
    (chartModelBasis E d) = _
  rw [hh.fderiv_eq (𝕜 := ℝ)]
  have hd := iteratedFDeriv_bilinear_apply_const
    ((contDiffAt_metricCoefficientsOnOpen U g x).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    (chartModelBasis E i) (chartModelBasis E j)
    ![chartModelBasis E d,chartModelBasis E e]
  rw [iteratedFDeriv_two_apply] at hd
  have hd' : DifferentiableAt ℝ (fderiv ℝ f) (x : E) := by
    have hf : ContDiffAt ℝ ∞ f (x : E) :=
      ((contDiffAt_metricCoefficientsOnOpen U g x).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    exact (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have heval := congrArg (fun A => A (chartModelBasis E d))
    (((ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E e)).hasFDerivAt.comp (x : E) hd'.hasFDerivAt).fderiv)
  exact heval.trans (by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,f,Matrix.cons_val_zero,Matrix.cons_val_one] using hd)

end IndexTheory
