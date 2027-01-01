/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Local logarithmic calculus on actual harmonic functions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The local logarithmic harmonic identity requires positivity only at the point
and differentiability in a neighborhood, not global positivity. -/
theorem laplacian_log_eq_neg_normGradSq_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x) (hpos : 0 < u x)
    (hharm : laplacian (LeviCivita g) g u x = 0) :
    laplacian (LeviCivita g) g (fun y => Real.log (u y)) x =
      -normGradSqFun g (fun y => Real.log (u y)) x := by
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hu.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
  have hlognear : ∀ᶠ t in 𝓝 (u x), DifferentiableAt ℝ Real.log t := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with t ht
    exact Real.differentiableAt_log ht
  have hlogderiv : DifferentiableAt ℝ (deriv Real.log) (u x) := by
    rw [Real.deriv_log']
    exact (hasDerivAt_inv hpos.ne').differentiableAt
  rw [laplacian_comp_of_eventually_differentiable (LeviCivita g) g hlognear hlogderiv
    hnear ((gradientFun_contMDiffAt g hu).mdifferentiableAt (by simp)), hharm, mul_zero, zero_add]
  rw [normGradSqFun_def, ← gradient_eq_gradFun,
    gradientFun_log g (hu.mdifferentiableAt (by simp)) hpos,
    SmoothRiemannianMetric.metric_inner_smul_self, Real.deriv_log',
    (hasDerivAt_inv hpos.ne').deriv]
  simp only [inv_pow, neg_mul]

/-- The actual gradient energy of a logarithm is the original energy divided by
its squared positive value. -/
theorem normGradSq_log_mul_sq
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hpos : 0 < u x) :
    normGradSqFun g (fun y => Real.log (u y)) x * u x ^ 2 = normGradSqFun g u x := by
  rw [normGradSqFun_def, ← gradient_eq_gradFun, gradientFun_log g hu hpos,
    SmoothRiemannianMetric.metric_inner_smul_self, normGradSqFun_def,
    ← gradient_eq_gradFun]
  field_simp [hpos.ne']

end DifferentialGeometry
