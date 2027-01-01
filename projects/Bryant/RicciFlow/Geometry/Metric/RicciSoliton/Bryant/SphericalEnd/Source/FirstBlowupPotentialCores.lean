/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DisjointPotentialCores
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPositiveMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCoreVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactSeparation
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow

/-! # First-stage compact charts capturing localized heat mass at almost every earlier time -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology ENNReal NNReal
universe u
namespace BryantBlueprint.FirstBlowupSlab
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {pole : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t pole l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
variable {q : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q)

/-- Disjoint compact chart pieces with a nonconstant test rounded from below. -/
structure RadiusAtlas.PotentialCores (s : (ofConjugateHeatFlowSupport ν).times)
    (W : Set ((ofConjugateHeatFlowSupport ν).flow.Slice s))
    (h : (ofConjugateHeatFlowSupport ν).flow.Slice s → ℝ) (δ : ℝ) (p : ℝ≥0) where
  finite : Finset ℕ
  index : ℕ → D.2.2.chartIndex
  interior_time : ∀ i, (s : ℝ) ∈ interior (D.2.2.chart (index i)).lim.times
  core : ∀ i, Set (D.2.2.chart (index i)).lim.Carrier
  weight : ℕ → ℝ
  compact : ∀ i, IsCompact (core i)
  in_window : ∀ i, (D.2.2.chart (index i)).lim.slice ⟨s,interior_subset (interior_time i)⟩ ''
    core i ⊆ W
  oscillation : ∀ i, ∀ x ∈ (D.2.2.chart (index i)).lim.slice
    ⟨s,interior_subset (interior_time i)⟩ '' core i, weight i ≤ h x ∧ h x ≤ weight i + δ
  disjoint : Pairwise (Disjoint on fun i => ((D.2.2.chart (index i)).lim.slice
    ⟨s,interior_subset (interior_time i)⟩ '' core i :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice s)))
  mass : (p : ℝ) < ∑ i ∈ finite,
    ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
      ((D.2.2.chart (index i)).lim.slice ⟨s,interior_subset (interior_time i)⟩ '' core i)

/-- Every bounded potential window admits nearly full-mass disjoint first-blowup
chart cores, for each time outside one null set on the physical backward band. -/
theorem RadiusAtlas.ae_potential_cores
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4))
    (hpt : (ofConjugateHeatFlowSupport ν).HasSingletonSlice b) {u v : ℝ}
    (hu : a + 1 < u) (huv : u ≤ v) (hv : v < b) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (ofConjugateHeatFlowSupport ν).times, s ∈ Icc u v →
      ∀ (W : Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s,hs⟩)),
      MeasurableSet W → ∀ (h : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s,hs⟩ → ℝ), Measurable h →
        ∀ δ > (0 : ℝ), ∀ p : ℝ≥0,
          (p : ℝ≥0∞) < ((ofConjugateHeatFlowSupport ν).conjugate.probability ⟨s,hs⟩).toMeasure W →
          Nonempty (D.PotentialCores ⟨s,hs⟩ W h δ p) := by
  classical
  let := D.2.2.countable
  obtain ⟨_,hsub⟩ := hpt
  filter_upwards [D.ae_positive_density_and_chart hc hu huv hv] with s hgood
  intro hs hband W hW h hm δ hδ p hp
  let st : (ofConjugateHeatFlowSupport ν).times := ⟨s,hs⟩
  let bt : (ofConjugateHeatFlowSupport ν).times := ⟨b,B.greatest.1⟩
  let ι := {i : D.2.2.chartIndex // s ∈ interior (D.2.2.chart i).lim.times}
  let φ (i : ι) := (D.2.2.chart i.val).lim
  let σ (i : ι) : (φ i).Carrier → (ofConjugateHeatFlowSupport ν).flow.Slice st :=
    (φ i).slice ⟨s,interior_subset i.2⟩
  let Ω := ((ofConjugateHeatFlowSupport ν).conjugate.probability st).toMeasure
  have hst : st < bt := hband.2.trans_lt hv
  have he (i : ι) : IsOpenEmbedding (σ i) := (φ i).isOpenEmbedding_slice_of_leftAccumulation _
    (isLeftAccumulationTime_Ioc hs)
  have hfull : ∀ᵐ y ∂Ω, y ∈ ⋃ i : ι, range (σ i) := by
    have hx := hgood hs hband ⟨bt,q⟩ hst
    have hr := (ofConjugateHeatFlowSupport ν).conjugate.probability_eq_kernel_of_subsingleton
      bt q st hst.le
    rw [show Ω = _ from hr]
    filter_upwards [hx] with y hy
    obtain ⟨i,hi,z,hz⟩ := hy.2
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,z,hz⟩
  obtain ⟨I,j,K,w,hK,hd,hp'⟩ := Ω.exists_disjoint_compact_potential_cores (fun i => range (σ i))
    (fun i => (he i).isOpen_range.measurableSet) hfull hW h hm hδ p hp
  let L (i : ℕ) := σ (j i) ⁻¹' K i
  have hL (i : ℕ) : σ (j i) '' L i = K i := image_preimage_eq_of_subset (hK i).2.1
  refine ⟨⟨I,fun n => (j n).1,fun n => (j n).2,L,w,fun i => ?_,fun i => ?_,
    fun i => ?_,fun m n hmn => ?_,?_⟩⟩
  · exact (he (j i)).isEmbedding.isCompact_iff.mpr ((hL i).symm ▸ (hK i).1)
  · change σ (j i) '' L i ⊆ W
    rw [hL]
    exact (hK i).2.2.1
  · change ∀ x ∈ σ (j i) '' L i, _
    rw [hL]
    exact (hK i).2.2.2
  · change Disjoint (σ (j m) '' L m) (σ (j n) '' L n)
    rw [hL,hL]
    exact hd hmn
  · change (p : ℝ) < ∑ i ∈ I, Ω.real (σ (j i) '' L i)
    simpa only [hL] using hp'

end BryantBlueprint.FirstBlowupSlab
