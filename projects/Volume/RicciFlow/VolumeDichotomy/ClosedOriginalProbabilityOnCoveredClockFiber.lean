/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeOriginalSliceFiber
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # The distinguished probability of a full-mass regular slice on the covered spacetime -/
noncomputable section
open MeasureTheory RicciFlow.Analysis.Heat.SmoothKernel
open Set Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)



/-- The original slice probability has a realization on the covered spacetime supported
on its physical time fiber whenever the given chart domains have full mass. Pulling it
back along the fiber embedding recovers the original measure on every measurable set. -/
theorem exists_covered_distinguished_probability_on_physical_slice
    (full : Q.times = Iic h) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H)
    (t : (P.originalOpenPairs none).times) (n : ℕ) :
    let S := P.originalOpenPairs none
    let V := P.originalAtlasSliceDomain σ K t n
    let X := CoveredRegularSpacetime S.flow (range fun i => (K i).lim) n
    let native (x : V) := SliceManifold.toSlice (F := S.flow) t.2 x.val
    let μ : Measure _ := S.conjugate.probability t
    μ (range native) = 1 → ∃ (e : V → X) (m : Measure X), IsClosedEmbedding e ∧
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : S.flow.regularPart)) ∧
      range e = {z | CoveredSpacetime.clock z = t} ∧ IsProbabilityMeasure m ∧
      m {z | CoveredSpacetime.clock z = t} = 1 ∧ m.comap e = μ.comap native ∧
      (μ.comap native).map e = m := by
  intro S V X native μ one
  obtain ⟨e, closed, pts, fiber⟩ := P.original_atlas_slice_is_closed_clock_fiber σ K conc t n
  have ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
  have non : S.times.Nontrivial := P.originalOpenPairs_nontrivial full none
  let : BorelSpace X := borelSpace_borelOf _
  let : BorelSpace (SliceManifold S.flow t n) := borelSpace_borelOf _
  have em : MeasurableEmbedding e := closed.measurableEmbedding
  have nEm : MeasurableEmbedding native :=
    (SliceManifold.measurableEmbedding_toSlice ord non t.2).comp
      (V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V))
  let law := μ.comap native
  let m := law.map e
  have prob : IsProbabilityMeasure law := ⟨by rw [show law = μ.comap native from rfl,
    nEm.comap_apply, image_univ, one]⟩
  let : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff em.measurable.aemeasurable).mpr prob
  have supported : m {z | CoveredSpacetime.clock z = t} = 1 := by
    rw [← fiber]
    change (law.map e) (range e) = 1
    rw [em.map_apply, preimage_range, measure_univ]
  exact ⟨e, m, closed, pts, fiber, inferInstance, supported, em.comap_map law, rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
