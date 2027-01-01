/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GlobalRegularComparison

/-! # Compact regular-slice exhaustion on the actual concentrated closed limits -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
open DifferentialGeometry.CheegerGromovCompactness
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : BorelSpace P.M := ⟨rfl⟩

/-- The compact-exhaustion input restricted to the all-times concentrated limits
selected from the classical closed flow in Proposition 2.2. -/
def ClosedConcentratedRegularSliceExhaustion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 < h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4) →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh.le b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (t : ℝ) (ht : t < h),
      let τ : Q.times := ⟨t,full.ge ht.le⟩
      ∀ (p : F.Slice ⟨t,ht⟩) (hintr : F.IsIntrinsicAt ⟨t,ht⟩)
        (hreg : ∀ x : F.Slice ⟨t,ht⟩, F.HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4),
      let R := goodSliceRealization F ordConnected_Iio
        (show (Iio h).Nontrivial from
          ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
        ht 4 p hreg hintr
      ∀ x : R.model.M, ∀ K : Set R.model.M, IsCompact K →
        ∃ c : RegularSliceComparison R.model.metric
        x (fun i => D.metric i t) (D.sliceKernel t)
        (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real (R.identify '' C)),
        K ⊆ c.domain

end RicciFlow.VolumeDichotomy
