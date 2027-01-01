/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Local logarithmic and reciprocal calculus for Poisson functions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The local logarithmic Laplacian identity requires positivity only at the point
and differentiability in a neighborhood, not global positivity. -/
theorem laplacian_log_eq_laplacian_div_sub_normGradSq
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x) (hpos : 0 < u x) :
    laplacian (LeviCivita g) g (fun y => Real.log (u y)) x =
      laplacian (LeviCivita g) g u x / u x -
        normGradSqFun g (fun y => Real.log (u y)) x := by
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
    hnear ((gradientFun_contMDiffAt g hu).mdifferentiableAt (by simp))]
  rw [normGradSqFun_def, ← gradient_eq_gradFun,
    gradientFun_log g (hu.mdifferentiableAt (by simp)) hpos,
    SmoothRiemannianMetric.metric_inner_smul_self, Real.deriv_log',
    (hasDerivAt_inv hpos.ne').deriv]
  simp only [inv_pow, neg_mul, div_eq_mul_inv]
  ring

/-- The reciprocal forcing term of a positive Poisson function has the exact
negative logarithmic-gradient relation used in the Bochner calculation. -/
theorem gradFun_const_div_eq_neg_mul_log
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hpos : 0 < u x) (δ : ℝ) :
    gradFun g (fun y => δ / u y) x =
      -(δ / u x) • gradFun g (fun y => Real.log (u y)) x := by
  have hd : HasDerivAt (fun t : ℝ => δ / t) (-δ / u x ^ 2) (u x) := by
    convert (hasDerivAt_const (u x) δ).div (hasDerivAt_id (u x)) hpos.ne' using 1
    · rfl
    · simp
  change gradientFun g (fun y => δ / u y) x =
    -(δ / u x) • gradientFun g (fun y => Real.log (u y)) x
  rw [gradientFun_comp g hd.differentiableAt hu, hd.deriv,
    gradientFun_log g hu hpos, smul_smul]
  congr 1
  field_simp

end DifferentialGeometry
