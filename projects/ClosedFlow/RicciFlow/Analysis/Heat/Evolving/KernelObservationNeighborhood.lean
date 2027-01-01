/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelChartNeighborhood

/-! # Relative neighborhoods at the original time faces -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- Physical time intervals and chart-ball images are represented by the same
closed observation box, including both original outer time faces. -/
theorem physical_product_subset_image (B : KernelObservationBox I M a b) :
    (Icc B.later b ×ˢ ((fun z => ((extChartAt I B.laterChart).symm
      ((toEuclidean (E := E)).symm z)).val) '' closedBall B.laterCenter B.laterRadius)) ×ˢ
    (Icc a B.earlier ×ˢ ((fun z => ((extChartAt I B.earlierChart).symm
      ((toEuclidean (E := E)).symm z)).val) '' closedBall B.earlierCenter B.earlierRadius)) ⊆
      B.pointMap '' B.observationSet := by
  rintro ⟨⟨t, x⟩, s, y⟩ ⟨⟨ht, z, hz, hzx⟩, hs, w, hw, hwy⟩
  refine ⟨((t, z), (-s, w)), ⟨⟨ht, hz⟩, ⟨?_, hw⟩⟩, ?_⟩
  · exact ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  · simp only [pointMap, neg_neg, hzx, hwy]

/-- A box centered at two original points contains a relative neighborhood of
any separated pair of times strictly beyond its inner time faces. -/
theorem image_mem_nhdsWithin_at_centers (B : KernelObservationBox I M a b)
    (hcenterLater : B.laterCenter = toEuclidean (E := E)
      (extChartAt I B.laterChart B.laterChart))
    (hcenterEarlier : B.earlierCenter = toEuclidean (E := E)
      (extChartAt I B.earlierChart B.earlierChart))
    {s t : ℝ} (has : a ≤ s) (htb : t ≤ b)
    (hlt : B.later < t) (hse : s < B.earlier) :
    B.pointMap '' B.observationSet ∈
      𝓝[kernelDomain M a b] ((t, (B.laterChart : M)), (s, (B.earlierChart : M))) := by
  have hst : s < t := hse.trans ((B.earlier_lt_buffer.trans
    (B.buffers_separated.trans B.buffer_lt_later)).trans hlt)
  let z : kernelDomain M a b := ⟨((t, (B.laterChart : M)), (s, (B.earlierChart : M))),
    has, hst, htb⟩
  have hl := core_chart_ball_image_mem_nhds (I := I) B.source B.laterChart B.laterRadius_pos
  have he := core_chart_ball_image_mem_nhds (I := I) B.source B.earlierChart B.earlierRadius_pos
  rw [← hcenterLater] at hl
  rw [← hcenterEarlier] at he
  have ct : Continuous (fun w : kernelDomain M a b => w.val.1.1) :=
    continuous_subtype_val.fst.fst
  have cx : Continuous (fun w : kernelDomain M a b => w.val.1.2) :=
    continuous_subtype_val.fst.snd
  have cs : Continuous (fun w : kernelDomain M a b => w.val.2.1) :=
    continuous_subtype_val.snd.fst
  have cy : Continuous (fun w : kernelDomain M a b => w.val.2.2) :=
    continuous_subtype_val.snd.snd
  apply (preimage_coe_mem_nhds_subtype (a := z)).mp
  filter_upwards [ct.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt),
    cx.continuousAt.preimage_mem_nhds hl,
    cs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hse),
    cy.continuousAt.preimage_mem_nhds he] with w ht hx hs hy
  exact B.physical_product_subset_image
    ⟨⟨⟨ht.le, w.property.2.2⟩, hx⟩, ⟨⟨w.property.1, hs.le⟩, hy⟩⟩

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
