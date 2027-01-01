/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Dimension transport of the same prescribed regular metric action -/
noncomputable section
open Set DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Only the dimension index of the same original atlas point is transported. -/
def actualAtlasDimensionCast
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s : ℝ)
    {n m : ℕ} (dim : n = m) (y : P.originalAtlasSliceDomain σ K s n) :
    P.originalAtlasSliceDomain σ K s m := dim ▸ y

@[simp] theorem actualAtlasDimensionCast_native
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s : ℝ)
    {n m : ℕ} (dim : n = m) (y : P.originalAtlasSliceDomain σ K s n) :
    ((P.actualAtlasDimensionCast σ K s dim y).val : (P.originalOpenPairs none).flow.regularPart) =
      (y.val : (P.originalOpenPairs none).flow.regularPart) := by
  cases dim
  rfl

/-- Conjugation by the proved dimension identity retains the literal regular
homothety, including all metric pullback data. -/
def actualAtlasHomothetyDimensionCast
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s t : ℝ)
    {n m : ℕ} (dim : n = m)
    (D : P.originalAtlasSliceDomain σ K s n ≃ₘ⟮𝓡 n, 𝓡 n⟯ P.originalAtlasSliceDomain σ K t n) :
    P.originalAtlasSliceDomain σ K s m ≃ₘ⟮𝓡 m, 𝓡 m⟯ P.originalAtlasSliceDomain σ K t m := dim ▸ D

@[simp] theorem actualAtlasHomothetyDimensionCast_apply
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s t : ℝ)
    {n m : ℕ} (dim : n = m)
    (D : P.originalAtlasSliceDomain σ K s n ≃ₘ⟮𝓡 n, 𝓡 n⟯ P.originalAtlasSliceDomain σ K t n)
    (y : P.originalAtlasSliceDomain σ K s m) :
    P.actualAtlasHomothetyDimensionCast σ K s t dim D y =
      P.actualAtlasDimensionCast σ K t dim (D (P.actualAtlasDimensionCast σ K s dim.symm y)) := by
  cases dim
  rfl

theorem actualAtlasHomothetyDimensionCast_metric
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s t : ℝ)
    {n m : ℕ} (dim : n = m)
    (D : P.originalAtlasSliceDomain σ K s n ≃ₘ⟮𝓡 n, 𝓡 n⟯ P.originalAtlasSliceDomain σ K t n)
    (a : ℝ) (ha : 0 < a)
    (scale : Diffeomorph.pullbackMetricCross
      ((SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen
        (P.originalAtlasSliceDomain σ K t n)) D =
      scaleMetric a ha ((SliceManifold.metric (P.originalOpenPairs none).flow s n).restrictOpen
        (P.originalAtlasSliceDomain σ K s n))) :
    Diffeomorph.pullbackMetricCross
      ((SliceManifold.metric (P.originalOpenPairs none).flow t m).restrictOpen
        (P.originalAtlasSliceDomain σ K t m)) (P.actualAtlasHomothetyDimensionCast σ K s t dim D) =
      scaleMetric a ha ((SliceManifold.metric (P.originalOpenPairs none).flow s m).restrictOpen
        (P.originalAtlasSliceDomain σ K s m)) := by
  cases dim
  exact scale

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
