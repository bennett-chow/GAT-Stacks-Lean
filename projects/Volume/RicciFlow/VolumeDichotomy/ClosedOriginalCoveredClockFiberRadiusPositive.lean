/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusZeroMass
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber

/-! # Positive original radius on the embedded distinguished clock fibers -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry RicciFlow.Geometry Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original distinguished slice law on the covered spacetime is concentrated
on points of the prescribed physical time and strictly positive original radius. -/
theorem original_covered_clock_fiber_positive_radius_ae
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) (n : ℕ) :
    let S := P.originalOpenPairs none
    let V := P.originalAtlasSliceDomain σ K t n
    let X := CoveredRegularSpacetime S.flow (range fun j => (K j).lim) n
    let native (x : V) := SliceManifold.toSlice (F := S.flow) t.2 x.val
    let μ : Measure _ := S.conjugate.probability t
    ∀ (e : V → X), IsClosedEmbedding e →
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : S.flow.regularPart)) →
      ∀ (ρ : S.flow.SpaceTime → ℝ≥0∞),
        (∀ j (y : (K j).lim.Carrier) s, ρ ((K j).lim.toSpaceTime (y,s)) =
          P.originalAncientChartRadius σ (K j) s y) →
        ∀ᵐ z ∂(μ.comap native).map e, CoveredSpacetime.clock z = (t : ℝ) ∧
          0 < ρ (CoveredRegularSpacetime.nativePoint z).val := by
  intro S V X native μ e closed point ρ idρ
  let c := hdim.symm ▸ hH
  let data := P.original_strict_past_setting full c
  let : SigmaCompactSpace (SliceManifold S.flow t n) :=
    SliceManifold.sigmaCompactSpace (data.ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold S.flow t n) := borelSpace_borelOf _
  let : BorelSpace X := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have en : MeasurableEmbedding native := (SliceManifold.measurableEmbedding_toSlice
    (F := S.flow) (n := n) (data.ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
    t.2).comp V.isOpenEmbedding'.measurableEmbedding
  let s : Iio h := ⟨t,(P.originalOpenPairs_times full none).le t.2⟩
  have pos := (P.original_chart_radius_positive_ae_on_selected_slices hdim full pole hH
    h17 hthree σ hσ s).1
  have pull := (en.ae_map_iff (μ := μ.comap native)).mp
    (show ∀ᵐ x ∂(μ.comap native).map native, _ from
      (en.map_comap μ).symm ▸ ae_restrict_of_ae (s := range native) pos)
  apply closed.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [pull] with x hx
  have same := point x
  have clk := congrArg (fun w : S.flow.regularPart => (w.val.time : ℝ)) same
  refine ⟨clk.trans x.val.property.1,?_⟩
  obtain ⟨j,h⟩ := mem_iUnion.mp x.property
  obtain ⟨ht,h⟩ := mem_iUnion.mp h
  obtain ⟨dim,y,hit⟩ := mem_iUnion.mp h
  have eqn : (K j).lim.toSpaceTime (y,⟨(t : ℝ),interior_subset ht⟩) =
      (x.val : S.flow.regularPart).val := congrArg (fun z : SliceManifold S.flow t n =>
        (z : S.flow.regularPart).val) hit
  have val : (K j).lim.slice ⟨(t : ℝ),interior_subset ht⟩ y = native x :=
    congrArg (SliceManifold.toSlice (F := S.flow) t.2) hit
  rw [same,← eqn,idρ]
  exact hx (K j) y (interior_subset ht) val

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
