/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYau
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian

/-!
# Logarithmic heat-density identities

Only pointwise calculus is used here. The imported log evolution identity has
no compactness or nonnegative-Ricci assumption; those hypotheses belong to the
later global Li–Yau estimate, which is not invoked.
-/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Integral.DivergenceTheorem Analysis.Parabolic.Harnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

omit [I.Boundaryless] in
/-- Positive-time logarithms of the heat density are spatially smooth. -/
theorem PositiveHeatKernel.log_smooth (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (K.density t x y)) := by
  intro y
  exact (Real.contDiffAt_log.2 (K.density_ne_zero ht x y)).comp_contMDiffAt
    (K.spatial_smooth t ht x y)

omit [I.Boundaryless] in
/-- The normalized logarithmic density is spatially smooth at positive times. -/
theorem PositiveHeatKernel.heatLogDensity_smooth (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (heatLogDensity n K.density t x) :=
  (K.log_smooth ht x).neg.sub contMDiff_const

/-- The scalar logarithm obeys the exact forward logarithmic heat equation. -/
theorem PositiveHeatKernel.log_evolution (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    deriv (fun s => Real.log (K.density s x y)) t =
      laplacian (LeviCivita g) g (fun z => Real.log (K.density t x z)) y +
      g.inner y (gradFun g (fun z => Real.log (K.density t x z)) y)
        (gradFun g (fun z => Real.log (K.density t x z)) y) := by
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.openInfinite 0 1 (by norm_num)
  have hs (s : ℝ) (h : s ∈ D.carrier) := K.spatial_smooth s h x
  have hl (s : ℝ) (h : s ∈ D.carrier) := K.log_smooth h x
  have hp (s : ℝ) (h : s ∈ D.carrier) := K.positive s h x
  have hder : HasDerivAt (fun s => K.density s x y)
      (ΔG g ⟨K.density t x, hs t ht⟩ y) t :=
    (K.heat_equation t ht x y).congr_deriv (laplacian_levi_eq g (hs t ht) y)
  have hh := heatSolution_log_evolution (D := D) g (fun s z => K.density s x z)
    hs hl hp ht hder
  rw [laplacian_levi_eq g (K.log_smooth ht x) y]
  exact hh

omit [I.Boundaryless] in
/-- The time derivative of the normalized logarithm, before substituting the
spatial logarithmic heat equation. -/
theorem PositiveHeatKernel.hasDerivAt_heatLogDensity (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => heatLogDensity n K.density s x y)
      (-(laplacian (LeviCivita g) g (K.density t x) y / K.density t x y) -
        (n : ℝ) / (2 * t)) t := by
  have hρ := (K.heat_equation t ht x y).log (K.density_ne_zero ht x y)
  have hscale := ((hasDerivAt_id t).const_mul (4 * Real.pi)).log
    (show 4 * Real.pi * t ≠ 0 by positivity)
  have hh := hρ.neg.sub (hscale.const_mul ((n : ℝ) / 2))
  convert hh using 1
  · rfl
  · simp only [id_eq]
    field_simp [ht.ne', K.density_ne_zero ht x y, Real.pi_ne_zero]

omit [I.Boundaryless] in
/-- Spatial gradients of the normalized logarithm are the negatives of the
gradients of the ordinary logarithm. -/
theorem PositiveHeatKernel.grad_heatLogDensity (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    gradFun g (heatLogDensity n K.density t x) y =
      -gradFun g (fun z => Real.log (K.density t x z)) y := by
  have hl := (K.log_smooth ht x).mdifferentiable (by simp) y
  unfold heatLogDensity
  rw [gradFun_sub g (f := fun z => -Real.log (K.density t x z))
    (h := fun _ => (n : ℝ) / 2 * Real.log (4 * Real.pi * t))
    hl.neg mdifferentiableAt_const, gradFun_neg g hl, Geometry.Operator.gradFun_const]
  simp

omit [SigmaCompactSpace M] in
/-- Compatibility of the unbundled entropy expression with the existing smooth
weighted-Laplacian API. -/
theorem weightedLaplacian_eq_bundled (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (y : M) :
    CheegerJiangNaber.weightedLaplacian g f h y =
      Geometry.Operator.weightedLaplacian g ⟨f, hf⟩ ⟨h, hh⟩ y := by
  unfold CheegerJiangNaber.weightedLaplacian Geometry.Operator.weightedLaplacian
  rw [laplacian_levi_eq g hh y]
  rfl

end CheegerJiangNaber
