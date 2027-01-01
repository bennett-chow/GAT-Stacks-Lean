/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Coordinates.Frozen
import RicciFlow.Analysis.Calculus.Derivative.LocalIsometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Actual isometric differential in frozen coordinates -/
set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open scoped ContDiff Manifold Topology NNReal
namespace RicciFlow.Geometry.Metric.Coordinates
variable {m n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The actual inverse chart frame at its own center is the tangent coordinate
identity. This ties the frozen metric construction to the actual manifold derivative. -/
theorem inverse_chart_frame_self (p : M) :
    (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) p).symmL ℝ p =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by
  rw [TangentBundle.symmL_trivializationAt (mem_chart_source H p),
    mfderivWithin_range_extChartAt_symm]
  rfl

/-- Frozen coordinates preserve the actual center tangent inner product. -/
theorem exists_center_linear_isometry (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ v w, inner ℝ (A v) (A w) = g.inner p v w := by
  obtain ⟨A, hA⟩ := exists_frozen_chart_linear_isometry g p
  refine ⟨A, ?_⟩
  intro v w
  have h := hA v w
  rw [inverse_chart_frame_self] at h
  exact h

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A smooth map has the actual manifold derivative as the strict derivative
of its preferred coordinate expression at the chart center. -/
theorem hasStrictFDerivAt_writtenInExtChartAt [I.Boundaryless]
    {f : M → N} {p : M} (hf : ContMDiffAt I J ∞ f p) :
    HasStrictFDerivAt (writtenInExtChartAt I J p f)
      (mfderiv I J f p : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (extChartAt I p p) := by
  have hc := (contMDiffAt_iff.mp hf).2
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hc
  have hd := (hf.mdifferentiableAt (by simp)).mfderiv_abuse
  rw [I.range_eq_univ, fderivWithin_univ] at hd
  rw [hd]
  exact hc.hasStrictFDerivAt (by simp)

/-- In the same fixed frozen source and target coordinates, an actual metric
preserving differential is a Euclidean isometry. The coordinate map is the
actual map read in its charts. -/
theorem normalized_coordinate_strict_isometry [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {p : M} (hf : ContMDiffAt I J ∞ f p)
    (hmetric : ∀ v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w)
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v w, inner ℝ (A v) (A w) = g.inner p v w)
    (hB : ∀ v w, inner ℝ (B v) (B w) = h.inner (f p) v w) :
    ∃ D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasStrictFDerivAt (fun y => B (writtenInExtChartAt I J p f (A.symm y))) D
        (A (extChartAt I p p)) ∧ ∀ v, ‖D v‖ = ‖v‖ := by
  let D := B.toContinuousLinearMap ∘L
    (mfderiv I J f p : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
      A.symm.toContinuousLinearMap
  have hf' := hasStrictFDerivAt_writtenInExtChartAt hf
  have hf'' : HasStrictFDerivAt (writtenInExtChartAt I J p f)
      (mfderiv I J f p : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (A.symm (A (extChartAt I p p))) := by
    simpa only [A.symm_apply_apply] using hf'
  have hcomp := B.toContinuousLinearMap.hasStrictFDerivAt.comp (A (extChartAt I p p))
    (hf''.comp (A (extChartAt I p p)) A.symm.toContinuousLinearMap.hasStrictFDerivAt)
  refine ⟨D, hcomp, ?_⟩
  intro v
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  congr 1
  change inner ℝ (B (mfderiv I J f p (A.symm v)))
    (B (mfderiv I J f p (A.symm v))) = inner ℝ v v
  exact (hB _ _).trans ((hmetric _ _).trans (by
    simpa only [A.apply_symm_apply] using (hA (A.symm v) (A.symm v)).symm))

end RicciFlow.Geometry.Metric.Coordinates
