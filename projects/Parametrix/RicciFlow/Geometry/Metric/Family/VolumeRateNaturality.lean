/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.BilinearTimeTrace
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # Naturality of the actual endpoint-safe metric volume rate -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Geometry.Metric.Family
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private def metricBilin (g : SmoothRiemannianMetric I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun v w => g.inner x v w)
    (fun _ _ _ => by simp only [map_add, add_apply])
    (fun _ _ _ => by simp only [map_smul, smul_apply])
    (fun _ _ _ => map_add _ _ _)
    (fun _ _ _ => map_smul _ _ _)

private theorem metricBilin_toMatrix (g : SmoothRiemannianMetric I M) (x : M) :
    LinearMap.BilinForm.toMatrix
      (chartBasisFamily x (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))
      (metricBilin g x) = chartGramMatrix g x x := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, chartBasisFamily_apply]
  rfl

/-- A fixed linear equivalence of tangent fibers which preserves the actual
metric families on the original slab preserves their endpoint-safe volume rates.
This includes different model spaces and their different coordinate bases. -/
theorem volumeRateWithin_eq_of_fiber_equiv
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {a b t : ℝ} (ht : t ∈ Icc a b) (hab : a < b) (x : M) (y : N)
    (e : TangentSpace I x ≃ₗ[ℝ] TangentSpace J y)
    (hd : ∀ v w : TangentSpace J y,
      DifferentiableWithinAt ℝ (fun r => (G r).inner y v w) (Icc a b) t)
    (heq : ∀ r ∈ Icc a b, ∀ v w : TangentSpace I x,
      (g r).inner x v w = (G r).inner y (e v) (e w)) :
    volumeRateWithin g a b t x = volumeRateWithin G a b t y := by
  let bv := chartBasisFamily x
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  let bw := chartBasisFamily y
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) y)
  have hunit : IsUnit (LinearMap.BilinForm.toMatrix bw (metricBilin (G t) y)).det := by
    rw [metricBilin_toMatrix]
    exact (chartGramMatrix_det_pos (G t) y
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) y)).ne'.isUnit
  have hh := RicciFlow.Analysis.Matrix.trace_inv_mul_derivWithin_of_bilinear_equiv
    bv bw e (fun r => metricBilin (G r) y) (fun r => metricBilin (g r) x)
    ht (uniqueDiffOn_Icc hab t ht) hunit
    (fun i j => hd (bw i) (bw j)) heq
  have hv (r : ℝ) (i j : Fin (Module.finrank ℝ E)) :
      metricBilin (g r) x (bv i) (bv j) = chartGramMatrix (g r) x x i j := by
    simp only [bv, chartBasisFamily_apply]
    rfl
  have hw (r : ℝ) (i j : Fin (Module.finrank ℝ F)) :
      metricBilin (G r) y (bw i) (bw j) = chartGramMatrix (G r) y y i j := by
    simp only [bw, chartBasisFamily_apply]
    rfl
  simp only [bv, bw, metricBilin_toMatrix, hv, hw] at hh
  exact congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) hh
end RicciFlow.Geometry.Metric.Family
