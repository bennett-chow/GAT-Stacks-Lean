/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartMovingMass
import RicciFlow.VolumeDichotomy.ClosedRegularChartCoreTransport

/-! # Initial mass of finitely many transported regular chart cores

The measure at each time is the original transition from the same later pole.
The pieces only need to be disjoint on the initial slice.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The mass of a finite union of chart compacts is continuous at the initial
slice when their initial images are disjoint. -/
theorem regular_charts_tendsto_kernel_real_union {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (p : F.SpaceTime) {s d : ℝ} (hsd : s ≤ d) (hdp : d < p.time)
    {ι : Type*} [Finite ι] (φ : ι → F.RegularChart)
    (hφ : ∀ j t, t ∈ Icc s d → t ∈ (φ j).openTimes)
    (K : ∀ j, Set (φ j).Carrier) (hK : ∀ j, IsCompact (K j)) :
    let r (t : Icc s d) : Iio h := ⟨t, (t.2.2.trans_lt hdp).trans p.time.2⟩
    let A (t : Icc s d) (j : ι) : Set (F.Slice (r t)) :=
      (φ j).slice ⟨t, (hφ j t t.2).1⟩ '' K j
    let μ (t : Icc s d) := F.kernel (r t) p.time (t.2.2.trans_lt hdp).le p.point
    let s₀ : Icc s d := ⟨s, le_rfl, hsd⟩
    Pairwise (fun i j => Disjoint (A s₀ i) (A s₀ j)) →
      Tendsto (fun t => (μ t).real (⋃ j, A t j)) (𝓝 s₀) (𝓝 ((μ s₀).real (⋃ j, A s₀ j))) := by
  classical
  let := Fintype.ofFinite ι
  intro r A μ s₀ hd
  let d₀ : Icc s d := ⟨d, hsd, le_rfl⟩
  have htime (j : ι) (t : Icc s d) : (t : ℝ) ∈ (φ j).kernelTimes p.time :=
    (φ j).mem_kernelTimes_of_mem_nhdsWithin ordConnected_Iio (hφ j t t.2).2
      (r t).2 p.time.2 (t.2.2.trans_lt hdp)
  have hcont (j : ι) : Continuous (fun t : Icc s d => (μ t).real (A t j)) :=
    regularChart_continuous_kernel_real_image F (φ j) p hsd (htime j s₀) (htime j d₀) (hK j)
  have hm (t : Icc s d) (j : ι) : MeasurableSet (A t j) :=
    ((hK j).image ((φ j).continuous_slice _)).measurableSet
  let (t : Icc s d) : IsProbabilityMeasure (μ t) :=
    (F.kernelProbability (r t) p.time (t.2.2.trans_lt hdp).le p.point).property
  have he : ∀ᶠ t in 𝓝 s₀, Pairwise (fun i j => Disjoint (A t i) (A t j)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    · exact (regular_charts_eventually_disjoint_compact_images (φ i) (φ j) (hφ i) (hφ j)
        (K i) (K j) (hK i) (hK j) s₀ (hd hij)).mono fun _ ht _ => ht
  have heq : (fun t => (μ t).real (⋃ j, A t j)) =ᶠ[𝓝 s₀]
      (fun t => ∑ j, (μ t).real (A t j)) :=
    he.mono fun t ht => measureReal_iUnion_fintype ht (hm t)
  rw [measureReal_iUnion_fintype hd (hm s₀)]
  exact (tendsto_finsetSum Finset.univ (fun j _ => (hcont j).continuousAt)).congr' heq.symm

end RicciFlow.VolumeDichotomy
