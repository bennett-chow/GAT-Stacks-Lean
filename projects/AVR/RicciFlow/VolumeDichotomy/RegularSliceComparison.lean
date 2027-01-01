/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.ZeroAVRRegularTimes
import RicciFlow.VolumeDichotomy.CenteredFlowChartCurvature
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Bamler III smooth convergence tested on an actual regular chart -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A spatial restriction of smooth regular-set convergence. Compact masses
are tested against the genuine distinguished measures of the same rows.
The source domain includes a neighborhood of the specified chart point. -/
structure RegularSliceComparison {d : ℕ} {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (limitMass : Set D → ℝ) where
  domain : Opens D
  contains : p ∈ domain
  seq : ℕ → ℕ
  strict : StrictMono seq
  embed : ℕ → domain → N
  localDiffeo : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (embed i)
  injective : ∀ i, Injective (embed i)
  metric : MetricCInfConvergenceOnCompacts
    (fun i => localPullMetric (G (seq i)) (embed i) (localDiffeo i))
    (g.restrictOpen domain) (g.restrictOpen domain)
  compactMass : ∀ C : Set domain, IsCompact C →
    Tendsto (fun i => (ν (seq i)).real ((embed i) '' C)) atTop
      (𝓝 (limitMass (Subtype.val '' C)))

/-- Point-kernel measures on the actual presenting closed flows at time t. -/
def ClosedNoncollapsedLimitPresentation.sliceKernel
    [NeZero (Module.finrank ℝ E)] {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (t : ℝ) (i : ℕ) : Measure N :=
  conjugateKernelMeasure (D.metric i)
    (heatKernelOverOfLocallySmooth (D.metric i) ordConnected_Icc (D.ricciFlow i).locallySmooth)
    h (D.pole i) t

/-- The one-time, compact-integral consequence of Bamler III, Theorem 2.5
and §15.1. The metric convergence is on the same embeddings as the
convergence of the distinguished kernel masses. Smooth convergence of the
positive densities implies this formulation even for positive-boundary-mass
compacts. The limit masses are those of the given pair in the given chart. -/
def ClosedFourDimensionalRegularSliceComparison (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (φ : F.RegularChart) (t : ℝ) (ht : t ∈ φ.openTimes) (x : φ.Carrier),
        let τ : Q.times := ⟨t,ι (φ.times_subset ht.1)⟩
        Nonempty (RegularSliceComparison (φ.metric t) x (fun i => D.metric i t) (D.sliceKernel t)
          (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real
            (φ.slice ⟨t,ht.1⟩ '' C)))

end RicciFlow.VolumeDichotomy

