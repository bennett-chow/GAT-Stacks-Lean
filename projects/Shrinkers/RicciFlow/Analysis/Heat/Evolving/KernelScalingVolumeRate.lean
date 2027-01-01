/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import DifferentialGeometry.Tensor.LinearAlgebra.Matrix.ScalarInverse

/-!
# Actual within-slab volume rate under parabolic scaling

The derivative is taken within the exact original closed slab, including both
faces. The constant metric factor cancels its inverse Gram factor, and the
inverse affine time map contributes the reciprocal physical scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Calculus
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual endpoint-safe volume rate transforms with reciprocal scale.
Only the original local metric regularity on the specified slab is used. -/
theorem volumeRateWithin_rescaledMetricFamily
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (c : ℝ) (hc : 0 < c) (t₀ t : ℝ)
    (ht : t ∈ Icc (c * (a - t₀)) (c * (b - t₀))) (x : M) :
    volumeRateWithin (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) t x =
        c⁻¹ * volumeRateWithin g a b (t₀ + t / c) x := by
  classical
  let e := parabolicTime c hc t₀
  have hmaps : MapsTo e.symm (Icc (e a) (e b)) (Icc a b) := by
    simpa only [OrderIso.symm_apply_apply] using
      e.symm.monotone.mapsTo_Icc (a := e a) (b := e b)
  have ht' : e.symm t ∈ Icc a b := hmaps ht
  have hg' : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
  have hd (i j : Fin (Module.finrank ℝ E)) : DifferentiableWithinAt ℝ
      (fun r => chartGramMatrix (g r) x x i j) (Icc a b) (e.symm t) :=
    ((hg'.contDiffOn_inner x (chartBasisVecFiber x i x)
      (chartBasisVecFiber x j x)).differentiableOn (by simp)) _ ht'
  have hderiv (i j : Fin (Module.finrank ℝ E)) :
      derivWithin (fun r => chartGramMatrix (rescaledMetricFamily g c hc t₀ r) x x i j)
        (Icc (e a) (e b)) t =
      derivWithin (fun r => chartGramMatrix (g r) x x i j) (Icc a b) (e.symm t) := by
    have hh := HasDerivWithinAt.const_mul c ((hd i j).hasDerivWithinAt.comp t
      (parabolicTime_symm_hasDerivAt c hc t₀ t).hasDerivWithinAt hmaps)
    have heq : (fun r => chartGramMatrix (rescaledMetricFamily g c hc t₀ r) x x i j) =
        (fun r => c * chartGramMatrix (g (e.symm r)) x x i j) := by
      funext r
      change chartGramMatrix (scaleMetric c hc (g (e.symm r))) x x i j = _
      rw [chartGram_scale]
      rfl
    rw [heq]
    have hcancel (d : ℝ) : c * (d * (1 / c)) = d := by field_simp
    simpa only [Function.comp_apply, hcancel] using!
      hh.derivWithin (uniqueDiffOn_Icc (e.strictMono hab) t ht)
  have hmat : Matrix.of (fun i j => derivWithin
      (fun r => chartGramMatrix (rescaledMetricFamily g c hc t₀ r) x x i j)
        (Icc (e a) (e b)) t) = Matrix.of (fun i j => derivWithin
      (fun r => chartGramMatrix (g r) x x i j) (Icc a b) (e.symm t)) := by
    ext i j
    exact hderiv i j
  unfold volumeRateWithin
  erw [hmat]
  change (1 / 2 : ℝ) * Matrix.trace
    ((chartGramMatrix (scaleMetric c hc (g (e.symm t))) x x)⁻¹ * _) = _
  rw [chartGram_scale, Matrix.inv_smul_field, Matrix.smul_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, e, parabolicTime_symm_apply]
  ring

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
