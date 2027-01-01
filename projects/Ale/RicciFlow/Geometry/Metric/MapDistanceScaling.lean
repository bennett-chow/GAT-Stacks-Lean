/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.MapDistance
import RicciFlow.Geometry.Metric.CompactDiameter

/-! # Quantitative distance and diameter bounds for C¹ maps

The source and target may have different smooth structures. A quadratic
metric bound gives the square-root distance factor for the actual metrics.
-/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A C¹ map with quadratic metric bound `Q` increases actual path distance
by at most `sqrt Q`; no completeness, compactness or surjectivity is needed. -/
theorem riemannianEDistOf_map_le_sqrt_mul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J 1 f) {Q : ℝ} (hQ : 0 < Q)
    (hbound : ∀ (x : M) (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ Q * g.inner x v v)
    (x y : M) : riemannianEDistOf h (f x) (f y) ≤
      ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g x y := by
  rw [← edistOf_scale Q hQ g]
  apply riemannianEDistOf_map_le_of_inner_le (scaleMetric Q hQ g) h hf
  exact hbound

/-- The image under the same C¹ map has the corresponding diameter bound,
including infinite diameters and empty sets. -/
theorem riemannianEDiamOf_image_le_sqrt_mul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J 1 f) {Q : ℝ} (hQ : 0 < Q)
    (hbound : ∀ (x : M) (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ Q * g.inner x v v)
    (s : Set M) : riemannianEDiamOf h (f '' s) ≤
      ENNReal.ofReal (Real.sqrt Q) * riemannianEDiamOf g s := by
  apply (riemannianEDiamOf_le_iff h (f '' s) _).mpr
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (riemannianEDistOf_map_le_sqrt_mul g h hf hQ hbound x y).trans
    (by gcongr; exact (riemannianEDiamOf_le_iff g s _).mp le_rfl x hx y hy)

end RicciFlow.Geometry.Metric
