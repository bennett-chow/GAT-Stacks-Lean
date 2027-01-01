/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusZeroMass

/-! # Eventual unit plateaus on the actual transition measures -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Positivity of the original chart radii for the prescribed transition
measure makes its actual inner cutoffs eventually equal one almost everywhere,
even on a chart family that accounts for only part of the total mass. -/
theorem original_spatial_radius_cutoffs_eventually_one_ae
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s : Iio h)
    (δ : ℕ → ℝ) (shrink : Tendsto δ atTop (𝓝 0)) :
    let τ : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
    let τo : (P.originalOpenPairs none).times := ⟨s,s.2,τ.2⟩
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K s 4
    let e (x : V) := SliceManifold.toSlice (F := F) τo.2 x.val
    ∀ χ : ℕ → V → ℝ, (∀ (j : ι) (p : (K j).lim.Carrier) (ht : (s : ℝ) ∈ (K j).lim.times)
      (x : V), (K j).lim.toSpaceTime (p,⟨s,ht⟩) = (x.val : F.regularPart).val →
      ∀ l, ENNReal.ofReal (2 * δ l) ≤ P.originalAncientChartRadius σ (K j) s p → χ l x = 1) →
    ∀ (t : Q.times) (hst : τ < t) (z : Q.flow.Slice t),
      ∀ᵐ x ∂(Q.flow.kernel τ t hst.le z).comap e, ∀ᶠ l in atTop, χ l x = 1 := by
  intro τ τo F V e χ plateau t hst z
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  let μ := Q.flow.kernel τ t hst.le z
  let : SigmaCompactSpace (SliceManifold F s 4) := SliceManifold.sigmaCompactSpace
    ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold F s 4) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have emb : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice
    (F := F) (n := 4) ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none) τo.2).comp V.isOpenEmbedding'.measurableEmbedding
  have pos := (P.original_chart_radius_positive_ae_on_selected_slices hdim full hpole hH h17 hthree
    σ hσ s).2 t hst z
  have pull := (emb.ae_map_iff (μ := μ.comap e)).mp
    (show ∀ᵐ x ∂(μ.comap e).map e, _ from
      (emb.map_comap μ).symm ▸ ae_restrict_of_ae (s := range e) pos)
  have small : Tendsto (fun l => ENNReal.ofReal (2 * δ l)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (shrink.const_mul 2)
  filter_upwards [pull] with x hx
  obtain ⟨j,h⟩ := mem_iUnion.mp x.property
  obtain ⟨ht,h⟩ := mem_iUnion.mp h
  obtain ⟨dim,p,hit⟩ := mem_iUnion.mp h
  have eqn : (K j).lim.toSpaceTime (p,⟨s,interior_subset ht⟩) = (x.val : F.regularPart).val :=
    congrArg (fun z : SliceManifold F s 4 => (z : F.regularPart).val) hit
  have val : (K j).lim.slice ⟨s,interior_subset ht⟩ p = e x := by
    exact congrArg (SliceManifold.toSlice (F := F) τo.2) hit
  filter_upwards [small.eventually (Iio_mem_nhds (hx (K j) p (interior_subset ht) val))] with l hl
  exact plateau j p _ x eqn l hl.le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
