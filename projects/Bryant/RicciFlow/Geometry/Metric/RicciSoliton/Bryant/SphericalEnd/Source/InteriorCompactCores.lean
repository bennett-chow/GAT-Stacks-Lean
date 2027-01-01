/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomMass
import RicciFlow.MeasureTheory.DisjointCompactCores

/-! # Disjoint compact chart cores capturing the distinguished measure on the inner tangent -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal ProbabilityTheory
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
variable {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
    {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (A : E.ZoomAtlas p)

/-- A finite measured family of compact cores, expressed in the genuine limit coordinates. -/
structure ZoomAtlas.CompactCores (s : (ofConjugateHeatFlowSupport ν).times) (q : ℝ≥0) where
  finite : Finset ℕ
  chartIndex : ℕ → A.chartIndex
  interior_time : ∀ n, (s : ℝ) ∈ interior (A.chart (chartIndex n)).lim.times
  core : ∀ n, Set (A.chart (chartIndex n)).lim.Carrier
  compact : ∀ n, IsCompact (core n)
  disjoint : Pairwise (Disjoint on (fun n : ℕ =>
    ((A.chart (chartIndex n)).lim.slice ⟨s,interior_subset (interior_time n)⟩ '' core n :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice s))))
  mass : (q : ℝ) < ∑ n ∈ finite,
    ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure.real
    ((A.chart (chartIndex n)).lim.slice ⟨s,interior_subset (interior_time n)⟩ '' core n)

/-- The union of slice charts whose time intervals contain the time in their interior. -/
def ZoomAtlas.interiorChartDomain (s : (ofConjugateHeatFlowSupport ν).times) :
    Set ((ofConjugateHeatFlowSupport ν).flow.Slice s) :=
  ⋃ i : {k : A.chartIndex // (s : ℝ) ∈ interior (A.chart k).lim.times},
    range ((A.chart i.1).lim.slice ⟨s,interior_subset i.2⟩)

/-- At a typical time the interior chart union carries the full distinguished measure. -/
theorem ZoomAtlas.ae_full_interior_chart_domain
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (ofConjugateHeatFlowSupport ν).times, s < 0 →
      ∀ᵐ x ∂((ofConjugateHeatFlowSupport ν).conjugate.probability ⟨s,hs⟩).toMeasure,
        x ∈ A.interiorChartDomain ⟨s,hs⟩ := by
  classical
  let V := ofConjugateHeatFlowSupport ν
  let := A.countable
  have hfront (i : A.chartIndex) : ∀ᵐ s : ℝ, s ∉ frontier (A.chart i).lim.times := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using
      (convex_iff_ordConnected.mpr (A.chart i).lim.ordConnected_times).addHaar_frontier volume
  filter_upwards [ZoomAtlas.ae_full_chart_mass E A hc,ae_all_iff.mpr hfront] with s hm hf
  intro hs hs₀
  let u : V.times := ⟨s,hs⟩
  let v : V.times := ⟨0,mem_Iic.mpr le_rfl⟩
  let ι := {i : A.chartIndex // s ∈ interior (A.chart i).lim.times}
  let φ := fun i : ι => (A.chart i.1).lim
  let σ (i : ι) : (φ i).Carrier → V.flow.Slice u :=
    (φ i).slice ⟨s,interior_subset i.2⟩
  let U (i : ι) : Set (V.flow.Slice u) := range (σ i)
  let Ω := (V.conjugate.probability u).toMeasure
  have hopen (i : ι) : IsOpenEmbedding (σ i) :=
    (φ i).isOpenEmbedding_slice_of_leftAccumulation _ (isLeftAccumulationTime_Iic hs)
  have hU : MeasurableSet (⋃ i, U i) :=
    MeasurableSet.iUnion fun i => (hopen i).isOpen_range.measurableSet
  have huv : u < v := hs₀
  have hnull (x : V.flow.Slice v) : V.flow.kernel u v huv.le x (⋃ i, U i)ᶜ = 0 := by
    apply measure_mono_null _ (hm hs hs₀ v x huv)
    intro y hy hgood
    obtain ⟨i,⟨z,w⟩,he⟩ := mem_iUnion.mp hgood
    have hw : (w : ℝ) = s := congrArg (fun z : V.flow.SpaceTime => (z.time : ℝ)) he
    have hi : s ∈ (A.chart i).lim.times := hw ▸ w.2
    have hi' : s ∈ interior (A.chart i).lim.times := by
      by_contra hn
      exact hf i ⟨subset_closure hi,hn⟩
    apply hy
    refine mem_iUnion.mpr ⟨⟨i,hi'⟩,z,?_⟩
    cases w with
    | mk w hwmem =>
      change w = s at hw
      subst w
      exact eq_of_heq (MetricFlow.SpaceTime.mk.inj he).2
  have hall : ∀ᵐ y ∂Ω, y ∈ ⋃ i, U i := by
    rw [ae_iff]
    change Ω (⋃ i, U i)ᶜ = 0
    rw [show Ω = V.flow.kernel u v huv.le ∘ₘ (V.conjugate.probability v).toMeasure from
      V.conjugate.reproduction u v huv.le,Measure.bind_apply hU.compl
      (V.flow.kernel u v huv.le).aemeasurable]
    simp only [hnull,lintegral_zero]
  exact hall

/-- On almost every negative slice, for every mass threshold below one, finitely many
pairwise disjoint compact images in interior charts have total conjugate mass above it. -/
theorem ZoomAtlas.ae_disjoint_compact_cores
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (ofConjugateHeatFlowSupport ν).times, s < 0 → ∀ q : ℝ≥0, q < 1 →
      Nonempty (A.CompactCores ⟨s,hs⟩ q) := by
  classical
  let V := ofConjugateHeatFlowSupport ν
  let := A.countable
  filter_upwards [A.ae_full_interior_chart_domain hc] with s hdom
  intro hs hs₀ q hq
  let u : V.times := ⟨s,hs⟩
  let ι := {i : A.chartIndex // s ∈ interior (A.chart i).lim.times}
  let φ := fun i : ι => (A.chart i.1).lim
  let σ (i : ι) : (φ i).Carrier → V.flow.Slice u :=
    (φ i).slice ⟨s,interior_subset i.2⟩
  let U (i : ι) : Set (V.flow.Slice u) := range (σ i)
  let Ω := (V.conjugate.probability u).toMeasure
  have hopen (i : ι) : IsOpenEmbedding (σ i) :=
    (φ i).isOpenEmbedding_slice_of_leftAccumulation _ (isLeftAccumulationTime_Iic hs)
  have hU : MeasurableSet (⋃ i, U i) :=
    MeasurableSet.iUnion fun i => (hopen i).isOpen_range.measurableSet
  have hall : ∀ᵐ y ∂Ω, y ∈ ⋃ i, U i := hdom hs hs₀
  have hΩ : Ω (⋃ i, U i) = 1 := by
    simpa only [measure_univ] using (ae_mem_iff_measure_eq hU.nullMeasurableSet).mp hall
  obtain ⟨I,j,K,hK,hd,hgt⟩ := Ω.exists_disjoint_compact_cores U
    (fun i => (hopen i).isOpen_range.measurableSet) q (by rw [hΩ]; exact_mod_cast hq)
  let L := fun n => σ (j n) ⁻¹' K n
  have himg (n : ℕ) : σ (j n) '' L n = K n := image_preimage_eq_of_subset (hK n).2
  refine ⟨⟨I,fun n => (j n).1,fun n => (j n).2,L,fun n => ?_,?_,?_⟩⟩
  · exact (hopen (j n)).isEmbedding.isCompact_iff.mpr ((himg n).symm ▸ (hK n).1)
  · intro n m hnm
    change Disjoint (σ (j n) '' L n) (σ (j m) '' L m)
    rw [himg,himg]
    exact hd hnm
  · change (q : ℝ) < ∑ n ∈ I, Ω.real (σ (j n) '' L n)
    simpa only [himg] using hgt

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
