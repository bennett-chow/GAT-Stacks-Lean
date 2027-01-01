/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartVolumeProfile
import RicciFlow.Bamler.MetricFlow.SliceChartVolume
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
/-! # Genuine canonical slice-volume profiles from countable regular-chart covers -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff BigOperators
universe u v
namespace Bamler.MetricFlow
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

theorem RegularChart.measurable_canonical_slice_volume_inter_range
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (φ : F.RegularChart) (hop : IsOpen φ.times) (n : ℕ)
    {E : Set F.SpaceTime} (hE : MeasurableSet E) :
    Measurable (fun t : ℝ =>
      let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
      riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
        ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
          (E ∩ range φ.toSpaceTime))) := by
  classical
  by_cases hn : φ.dim = n
  · subst n
    have hpre := hE.preimage φ.isOpenEmbedding_toSpaceTime.continuous.measurable
    have hm := φ.measurable_volume_sections hop (E := φ.toSpaceTime ⁻¹' E) hpre
    have hext := hm.dite (measurable_const (a := (0 : ℝ≥0∞))) hop.measurableSet
    convert hext using 1
    funext t
    let : SigmaCompactSpace (SliceManifold F t φ.dim) :=
      SliceManifold.sigmaCompactSpace hI hIn
    by_cases ht : t ∈ φ.times
    · rw [dite_eq_left ht]
      have hot : t ∈ φ.openTimes :=
        ⟨ht, mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ht)⟩
      have hrange :
          (fun z : SliceManifold F t φ.dim => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
            range φ.toSpaceTime = range (φ.toSliceManifold hot rfl) := by
        ext z
        constructor
        · rintro ⟨⟨x, s⟩, hx⟩
          have hs : (s : ℝ) = t :=
            (congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hx).trans z.time_val
          obtain rfl : s = ⟨t, ht⟩ := Subtype.ext hs
          refine ⟨x, ?_⟩
          apply SliceManifold.ext
          exact Subtype.ext hx
        · rintro ⟨x, rfl⟩
          exact ⟨(x, ⟨t, ht⟩), rfl⟩
      rw [preimage_inter, hrange]
      exact φ.volume_inter_range_toSliceManifold hI hIn hot rfl
        (hE.preimage (continuous_subtype_val.comp SliceManifold.continuous_val).measurable)
    · rw [dite_eq_right ht]
      have hempty :
          (fun z : SliceManifold F t φ.dim => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
            (E ∩ range φ.toSpaceTime) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨_, ⟨⟨x, s⟩, hx⟩⟩
        have hs : (s : ℝ) = t :=
          (congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hx).trans z.time_val
        exact ht (hs ▸ s.2)
      rw [hempty, measure_empty]
  · have hz (t : ℝ) :
        (fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
          (E ∩ range φ.toSpaceTime) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨_, ⟨⟨a, s⟩, ha⟩⟩
      obtain ⟨ψ, hψ, b, rfl⟩ := z.exists_eq_toSliceManifold
      exact hn ((φ.dim_eq_of_toSpaceTime_eq_of_mem ψ s.2 hψ.1.1 ha).trans hψ.2)
    have heq : (fun t : ℝ =>
        let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
        riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
          ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
            (E ∩ range φ.toSpaceTime))) = fun _ => 0 := by
      funext t
      rw [hz t, measure_empty]
    rw [heq]
    exact measurable_const

theorem measurable_canonical_slice_volume_of_countable_regularCharts
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {ι : Type v} [Countable ι] (φ : ι → F.RegularChart)
    (hop : ∀ i, IsOpen (φ i).times) {E : Set F.SpaceTime}
    (hcover : E ⊆ ⋃ i, range (φ i).toSpaceTime)
    (hE : ∀ i, MeasurableSet ((φ i).toSpaceTime ⁻¹' E)) (n : ℕ) :
    Measurable (fun t : ℝ =>
      let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
      riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
        ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹' E)) := by
  classical
  let μ (t : ℝ) : Measure (SliceManifold F t n) := by
    let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
    exact riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
  change Measurable (fun t => μ t
    ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹' E))
  have hEfull : MeasurableSet E := by
    have heq : E = ⋃ i, (φ i).toSpaceTime '' ((φ i).toSpaceTime ⁻¹' E) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, x, hx⟩ := mem_iUnion.mp (hcover hz)
        exact mem_iUnion.mpr ⟨i, x, (show (φ i).toSpaceTime x ∈ E from hx.symm ▸ hz), hx⟩
      · intro hz
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
        exact hx
    rw [heq]
    exact MeasurableSet.iUnion (fun i =>
      (φ i).isOpenEmbedding_toSpaceTime.measurableEmbedding.measurableSet_image' (hE i))
  rcases isEmpty_or_nonempty ι with hi | hi
  · let : IsEmpty ι := hi
    have he : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by
      simpa only [iUnion_of_empty, mem_empty_iff_false] using hcover hz)
    simp only [he, preimage_empty, measure_empty]
    exact measurable_const
  · let : Nonempty ι := hi
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let U : ℕ → Set F.SpaceTime := fun k => range (φ (e k)).toSpaceTime
    let D := disjointed U
    have hU (k : ℕ) : MeasurableSet (U k) :=
      (φ (e k)).isOpenEmbedding_toSpaceTime.isOpen_range.measurableSet
    have hD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.disjointed hU k
    have hsub (k : ℕ) : D k ⊆ range (φ (e k)).toSpaceTime := disjointed_subset U k
    have hcov : E ⊆ ⋃ k, D k := by
      rw [iUnion_disjointed]
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
      obtain ⟨k, rfl⟩ := he i
      exact mem_iUnion.mpr ⟨k, hi⟩
    have hm (k : ℕ) : Measurable (fun t => μ t
        ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
          (E ∩ D k))) := by
      have h := (φ (e k)).measurable_canonical_slice_volume_inter_range hI hIn
        (hop (e k)) n (hEfull.inter (hD k))
      have hs : (E ∩ D k) ∩ range (φ (e k)).toSpaceTime = E ∩ D k :=
        inter_eq_left.mpr (fun _ hz => hsub k hz.2)
      simpa only [hs] using h
    have heq : (fun t => μ t
        ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹' E)) =
        fun t => ∑' k, μ t
          ((fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ⁻¹'
            (E ∩ D k)) := by
      funext t
      let f := fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)
      have hf : Measurable f :=
        (continuous_subtype_val.comp SliceManifold.continuous_val).measurable
      have hs : f ⁻¹' E = ⋃ k, f ⁻¹' (E ∩ D k) := by
        ext z
        constructor
        · intro hz
          obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hz)
          exact mem_iUnion.mpr ⟨k, hz, hk⟩
        · intro hz
          obtain ⟨k, hk⟩ := mem_iUnion.mp hz
          exact hk.1
      have hd : Pairwise (fun j k => Disjoint (f ⁻¹' (E ∩ D j))
          (f ⁻¹' (E ∩ D k))) := by
        intro j k hjk
        exact ((disjoint_disjointed U hjk).mono inter_subset_right
          inter_subset_right).preimage f
      change μ t (f ⁻¹' E) = _
      rw [hs, measure_iUnion hd (fun k => (hEfull.inter (hD k)).preimage hf)]
    rw [heq]
    exact Measurable.tsum hm

end Bamler.MetricFlow
