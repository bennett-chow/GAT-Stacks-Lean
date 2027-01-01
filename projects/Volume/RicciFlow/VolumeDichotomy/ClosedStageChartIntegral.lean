/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDimension
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Integrating the actual closed-row density through a native chart

For each strict interior source time, compose the time-dependent support slice
map with the prescribed spatial chart embedding. Every nonnegative function
has the same integral on its physical image. The measure on the domain uses
the actual parabolic chart metric.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M] [Nonempty M]

/-- Integrals over an arbitrary set of the prescribed chart compute the
original nonnegative integral on its actual image, with no boundary assumption. -/
theorem closedStageChart_setLIntegral_eq {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart) (t : φ.times)
    (ht : (t : ℝ) < h) (ha : -((n : ℝ) + 1) < (t : ℝ))
    (e : M → φ.Carrier) (he : IsLocalDiffeomorph (𝓡 d) (𝓡 φ.dim) ∞ e)
    (hi : Function.Injective e) (B : Set M) (f : N → ℝ≥0∞) :
    let emb := closedActualSliceCoordinates hh n g hg p φ t ht ∘ e
    ∫⁻ x in B, f (emb x) ∂riemannianVolumeMeasure (𝓡 d) M (localPullMetric (φ.metric t) e he) =
      ∫⁻ y in emb '' B, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (g t) := by
  intro emb
  let τ := closedActualSliceCoordinates hh n g hg p φ t ht
  have hdim := closedActualSliceChart_dim_eq hh n g hg p φ t ht ha (e (Classical.arbitrary M))
  have hτ : IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ τ :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (closedActualSliceCoordinates_localDiffeomorph hh n g hg p φ t ht hdim)
  have hmet : localPullMetric (g t) τ hτ = φ.metric t := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    exact (closedActualSliceCoordinates_smooth_metric hh n g hg p φ t ht hdim).2 x v w
  have hcomp := isLocalDiffeomorph_comp hτ he
  have hcompmet : localPullMetric (g t) emb hcomp = localPullMetric (φ.metric t) e he := by
    change localPullMetric (g t) (τ ∘ e) hcomp = _
    rw [← localPullMetric_comp _ _ _ hτ he hcomp, hmet]
  rw [← hcompmet]
  let : BorelSpace N := ⟨rfl⟩
  let : BorelSpace M := ⟨rfl⟩
  exact (setLIntegral_image_of_injective_local_isometry _ _ emb hcomp
    ((closedActualSliceCoordinates_openEmbedding hh n g hg p φ t ht ha).injective.comp hi)
    (fun x v w => localPullMetric_inner (g t) emb hcomp x v w) B f).symm

end RicciFlow.VolumeDichotomy
