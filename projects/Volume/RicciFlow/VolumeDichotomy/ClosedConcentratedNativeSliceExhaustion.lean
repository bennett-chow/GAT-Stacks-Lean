/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeCompactExhaustion
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientActualPair
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceExhaustion

/-! # Compact regular-slice exhaustion on the actual concentrated closed limits -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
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

/-- The entropy reference on the given closed presentation and the two closed-flow radius
results supply the compact comparison needed on any wholly regular intrinsic interior slice. -/
theorem closedConcentratedRegularSliceExhaustion_of_regular_chart_entropy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N]
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (ages : ClosedRegularChartEntropyReference E N) :
    ClosedConcentratedRegularSliceExhaustion E N := by
  intro _ _ dim h hh b Q full _ pole conc P inc F t ht τ p hintr hreg R x C compact
  obtain ⟨σ,_,data⟩ :=
    P.original_native_compact_exhaustion_of_regular_chart_entropy dim full pole conc h17 hthree ages
  let compare (A : MetricFlowPair (Iio h)) :=
    ∀ (t : A.times) (times : A.times.OrdConnected) (nontriv : A.times.Nontrivial),
      letI : SigmaCompactSpace (SliceManifold A.flow t 4) :=
        SliceManifold.sigmaCompactSpace times nontriv
      ∀ (y : SliceManifold A.flow t 4) (K : Set (SliceManifold A.flow t 4)), IsCompact K →
        ∃ c : RegularSliceComparison (SliceManifold.metric A.flow t 4) y (fun i => P.metric i t)
          (P.sliceKernel t) (fun B => (A.conjugate.probability t : Measure (A.flow.Slice t)).real
            (SliceManifold.toSlice t.2 '' B)), K ⊆ c.domain
  have original : compare (P.originalOpenPairs none) := by
    intro s _ _ y K hK
    have allSets := data s
    dsimp only at allSets
    rw [dim] at allSets
    obtain ⟨c,covers,_⟩ := allSets y K hK
    exact ⟨c,covers⟩
  have prescribed : compare (closedOriginalStrictPastPair Q full) :=
    (P.originalOpenPairs_limit_eq_prescribed full) ▸ original
  exact prescribed ⟨t,ht⟩ ordConnected_Iio (show (Iio h).Nontrivial from
    ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩) x C compact

end RicciFlow.VolumeDichotomy
