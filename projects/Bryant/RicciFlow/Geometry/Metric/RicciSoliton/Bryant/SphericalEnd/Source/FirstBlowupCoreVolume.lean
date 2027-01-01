/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactMass

/-! # Physical volume and conjugate probability of compact cores in a first blowup -/
noncomputable section
open Set Filter Function MeasureTheory Topology Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Integral.Measure
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology Manifold ContDiff ENNReal NNReal
attribute [local instance 2] borelOf borelSpace_borelOf
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
  {q : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q)

/-- The image of the fixed chart core inside the actual smooth closed source. -/
def RadiusAtlas.physicalCore (i : D.2.2.chartIndex) (s : ℝ) (L : Set (D.2.2.chart i).lim.Carrier)
    (n : ℕ) : Set S.Space := by
  classical
  let K := D.2.2.chart i
  exact if hn : s ∈ (K.chart n).times then
    Subtype.val '' ((K.chart n).slice ⟨s,hn⟩ '' (K.toCarrier n '' L)) else ∅

/-- The definition agrees with the iterated image in the canonical supported stage. -/
theorem RadiusAtlas.physicalCore_eq (i : D.2.2.chartIndex) {s : ℝ} (n : ℕ)
    (ht : s ∈ ((D.2.2.chart i).chart n).times) (L : Set (D.2.2.chart i).lim.Carrier) :
    D.physicalCore i s L n = Subtype.val '' (((D.2.2.chart i).chart n).slice ⟨s,ht⟩ ''
      ((D.2.2.chart i).toCarrier n '' L)) := by
  classical
  exact dite_eq_left ht

/-- Every nonempty limit chart has the dimension of the original closed Ricci flows. -/
theorem RadiusAtlas.chart_dim (i : D.2.2.chartIndex) (s : (D.2.2.chart i).lim.times)
    (hs : (s : ℝ) < b) (y : (D.2.2.chart i).lim.Carrier) : (D.2.2.chart i).lim.dim = 4 := by
  let K := D.2.2.chart i
  obtain ⟨n,hn,_,hD⟩ := K.eventually_embedding.exists
  let φ := K.chart n
  have hd := (B.stageChart_pullMetric B.rescaled (D.1 n) φ ⟨s,hn s.2⟩ hs (K.toCarrier n y)).1
  have h := ((hD y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Euc K.lim.dim) = Module.finrank ℝ (Euc φ.dim) at h
  simpa only [finrank_euclideanSpace_fin,hd,K] using h

private theorem stage_volume (B : FirstBlowupSlab S t p l a b) (j : ℕ)
    (φ : (ofConjugateHeatFlowSupport (B.measure B.rescaled j)).flow.RegularChart)
    (s : φ.times) (hs : (s : ℝ) < b) {U : Set φ.Carrier} (hU : MeasurableSet U) :
    riemannianVolumeMeasure (𝓡 φ.dim) _ (φ.metric s) U =
      riemannianVolumeMeasure (𝓡 4) _ (B.metric j s) (Subtype.val '' (φ.slice s '' U)) := by
  let π : φ.Carrier → S.Space := fun x => (φ.slice s x).val
  have heq : Subtype.val '' (φ.slice s '' U) = π '' U :=
    Set.image_image (fun x : (ofConjugateHeatFlowSupport (B.measure B.rescaled j)).flow.Slice
      ⟨s,φ.times_subset s.2⟩ => x.val) (φ.slice s) U
  refine Eq.trans ?_ (congrArg (fun T : Set S.Space =>
    riemannianVolumeMeasure (𝓡 4) S.Space (B.metric j s) T) heq.symm)
  rcases isEmpty_or_nonempty φ.Carrier with h | hx
  · have hu := Set.eq_empty_of_isEmpty U
    rw [hu,Set.image_empty π,measure_empty,measure_empty]
  obtain ⟨_,hinj,hD,hg⟩ := B.stageChart_pullMetric B.rescaled j φ s hs (Classical.choice hx)
  have hh (z : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) z) :=
    DifferentialGeometry.localPullMetric_inner (B.metric j s) π hD z v w
  rw [hg] at hh
  exact riemannianVolumeMeasure_image_eq_of_injective_local_isometry (φ.metric s)
    (B.metric j s) π hD hinj hh hU

/-- The rescaled physical volumes converge for every compact chart core, including
cores with positive-measure boundary. -/
theorem RadiusAtlas.tendsto_physicalCore_volume (i : D.2.2.chartIndex)
    {s : ℝ} (ht : s ∈ (D.2.2.chart i).lim.times) (hs : s < b)
    {L : Set (D.2.2.chart i).lim.Carrier} (hL : IsCompact L) :
    Tendsto (fun n => riemannianVolumeMeasure (𝓡 4) S.Space (B.metric (D.1 n) s)
      (D.physicalCore i s L n)) atTop (𝓝 (riemannianVolumeMeasure (𝓡 (D.2.2.chart i).lim.dim)
        (D.2.2.chart i).lim.Carrier ((D.2.2.chart i).lim.metric s) L)) := by
  let K := D.2.2.chart i
  apply (K.tendsto_volume_compact_image ht hL).congr'
  filter_upwards [K.eventually_embedding] with n hn
  have hn' := hn.1 ht
  calc
    _ = riemannianVolumeMeasure (𝓡 4) S.Space (B.metric (D.1 n) s)
        (Subtype.val '' ((K.chart n).slice ⟨s,hn'⟩ '' (K.toCarrier n '' L))) :=
      stage_volume B (D.1 n) (K.chart n) ⟨s,hn'⟩ hs
        (hL.image hn.2.2.contMDiff.continuous).measurableSet
    _ = _ := congrArg _ (D.physicalCore_eq i n hn' L).symm

set_option maxHeartbeats 1000000 in
-- Comparing the canonical flow with its supported stage reduces dependent slice projections.
/-- At the same stages and on the very same core, the actual marked conjugate heat
kernel measure also converges, to the distinguished conjugate mass of that core. -/
theorem RadiusAtlas.tendsto_physicalCore_mass (i : D.2.2.chartIndex)
    {s : ℝ} (hs : s ∈ interior (D.2.2.chart i).lim.times)
    {L : Set (D.2.2.chart i).lim.Carrier} (hL : IsCompact L) :
    Tendsto (fun n => conjugateKernelMeasure (B.metric (D.1 n))
      (B.normalizedKernel (D.1 n) (B.kernel (D.1 n)))
      b (B.physicalPole (D.1 n)) s (D.physicalCore i s L n))
      atTop (𝓝 (chartImageMass (ofConjugateHeatFlowSupport ν).conjugate
        (D.2.2.chart i).lim s L)) := by
  let K := D.2.2.chart i
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  apply (K.tendsto_chartImageMass D.2.2.setting hs hL).congr'
  filter_upwards [K.eventually_embedding] with n hn
  have ht := hn.1 (interior_subset hs)
  let st : Ioc a b := ⟨s,(K.chart n).times_subset ht⟩
  let i' := D.1 n
  let μ := B.measure B.rescaled i'
  let m := (ofConjugateHeatFlowSupport μ).conjugate.probability st
  let V := (K.chart n).slice ⟨s,ht⟩ '' (K.toCarrier n '' L)
  have he := MeasurableEmbedding.subtype_coe (Measure.isClosed_support
    (μ := (μ.probability st : Measure ((B.flow B.rescaled i').Slice st)))).measurableSet
  have h := (he.map_apply (μ := m.toMeasure) (Subtype.val '' V)).trans
    (congrArg m.toMeasure (he.injective.preimage_image V))
  have hrow := ofConjugateHeatFlowSupport_map_probability μ st
  have hsource := (B.flow B.rescaled i').conjugateHeatKernelOfGreatest_probability
    B.greatest (B.physicalPole i') st
  have hK := metricFlowOfRicciFlowOn_kernel ordConnected_Ioc (B.ricci i') (B.rescaled i')
    (s := st) (t := ⟨b,B.greatest.1⟩) st.2.2 (B.physicalPole i')
  have hmap : m.toMeasure.map Subtype.val = conjugateKernelMeasure (B.metric i')
      (B.normalizedKernel i' (B.kernel i')) b (B.physicalPole i') s := hrow.trans (hsource.trans hK)
  have h' := (congrArg (fun μ : Measure S.Space => μ (Subtype.val '' V)) hmap).symm.trans h
  have hm : chartImageMass (B.measure B.rescaled i').onSupport (K.chart n) s (K.toCarrier n '' L) =
      m.toMeasure V := dite_eq_left ht
  refine (hm.trans h'.symm).trans ?_
  exact congrArg _ (D.physicalCore_eq i n ht L).symm

end BryantBlueprint.FirstBlowupSlab
