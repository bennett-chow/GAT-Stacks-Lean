/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import RicciFlow.Geometry.Metric.Family.VolumeRateNaturality
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # The same endpoint metric witnesses and volume rate on an open core -/

noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Restriction to a fixed open core preserves actual local endpoint metric
witnesses throughout the same closed slab. -/
theorem LocallySmoothOn.restrictOpen
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (hab : a < b) (U : TopologicalSpace.Opens M) :
    LocallySmoothOn (fun t => (g t).restrictOpen U) (Icc a b) := by
  apply locallySmoothOn_of_pullback_inner g hab hg
    (fun t => (g t).restrictOpen U) Subtype.val contMDiff_subtype_val
  intro t _ x v w
  simpa only [mfderiv_subtype_val_apply] using
    SmoothRiemannianMetric.restrictOpen_inner (g t) U x v w

omit [I.Boundaryless] in
/-- The actual within-time volume rate is unchanged by restriction to an open
core, including both endpoints of the original time interval. -/
theorem volumeRateWithin_restrictOpen
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (ht : t ∈ Icc a b)
    (U : TopologicalSpace.Opens M) (x : U) :
    volumeRateWithin (fun r => (g r).restrictOpen U) a b t x =
      volumeRateWithin g a b t x.val := by
  apply volumeRateWithin_eq_of_fiber_equiv
    (fun r => (g r).restrictOpen U) g ht hab x x.val (LinearEquiv.refl ℝ _)
  · intro v w
    exact ((hg.contDiffOn_inner x.val v w).differentiableOn (by simp)) t ht
  · intro r _ v w
    erw [SmoothRiemannianMetric.restrictOpen_inner]
end RicciFlow.Geometry.Metric.Family
