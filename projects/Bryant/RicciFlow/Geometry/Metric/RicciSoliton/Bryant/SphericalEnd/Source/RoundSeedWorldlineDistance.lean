/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedLengthIsometry
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-! # Exact distances at every time in the synchronized round marking -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.SmoothFlow
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

def negTime (t : Iio (0 : ℝ)) : C.chart.times := ⟨t, C.times_eq.symm ▸ t.2⟩

include C in
theorem negative_subset : Iio (0 : ℝ) ⊆ V.times := fun r hr =>
  C.chart.times_subset (C.negTime ⟨r, hr⟩).2

/-- The native slice bijection of the global chart, with its actual metric topology. -/
def sliceHomeomorph (t : Iio (0 : ℝ)) :
    C.chart.Carrier ≃ₜ V.flow.Slice ⟨t, C.negative_subset t.2⟩ :=
  let r := C.negTime t
  let h := C.chart.isOpenEmbedding_slice_of_leftAccumulation r
    (isLeftAccumulationTime_of_Ioo_subset (show (t : ℝ)-1 < t by linarith)
      (fun _ h => C.negative_subset (h.2.trans t.2)))
  (Equiv.ofBijective (C.chart.slice r) ⟨h.injective, C.onto r⟩).toHomeomorphOfContinuousOpen
    h.continuous h.isOpenMap

/-- The cylinder-to-flow coordinates at all times come from the same worldline diffeomorphism. -/
def coordinates : SliceCoordinates RoundCylinder (V.flow.restrict C.negative_subset) := fun t =>
  C.coord.symm.toHomeomorph.trans (C.sliceHomeomorph t)

/-- Intrinsicity globalizes the local distance identity in both directions. -/
theorem coordinate_distance (hi : V.flow.IsIntrinsic) (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    edist (C.coordinates t x) (C.coordinates t y) = cylinderSliceEDist t x y := by
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  let G := cylinderSliceMetric t
  let X := RiemannianSlice G
  let E : X ≃ₜ V.flow.Slice ⟨t, C.negative_subset t.2⟩ :=
    (RiemannianSlice.homeomorph G).symm.trans (C.coordinates t)
  have hlocal (p : X) : ∀ᶠ q in 𝓝 p, edist (E p) (E q) = edist p q := by
    let c : X → C.chart.Carrier := fun q => C.coord.symm ((RiemannianSlice.homeomorph G).symm q)
    have hc : Continuous c := C.coord.symm.continuous.comp
      (RiemannianSlice.homeomorph G).symm.continuous
    obtain ⟨U, hU, hu⟩ := C.chart.localIsometry (C.negTime t) (c p)
    have hf := C.coord.isLocalDiffeomorph
    obtain ⟨B, hB, hb⟩ := exists_nhds_pair_distance_of_localPullMetric G C.coord hf
      C.coord.injective (c p)
    have hg : localPullMetric G C.coord hf = C.chart.metric t := by
      ext z v w
      rw [localPullMetric_inner]
      exact (C.inner_eq t z v w).symm
    filter_upwards [hc.continuousAt.tendsto.eventually (inter_mem hU hB)] with q hq
    have h₁ := hu (c p) (mem_of_mem_nhds hU) (c q) hq.1
    have h₂ := hb (c p) (mem_of_mem_nhds hB) (c q) hq.2
    rw [hg] at h₂
    change edist (C.chart.slice (C.negTime t) (c p)) (C.chart.slice (C.negTime t) (c q)) = _
    rw [h₁]
    change riemannianEDistOf (C.chart.metric t) (c p) (c q) = _
    rw [h₂]
    simp only [c, Diffeomorph.apply_symm_apply]
    rfl
  have h := (RiemannianSlice.isLengthSpace G).isometry_of_locally_edist_eq
    (hi ⟨t, C.negative_subset t.2⟩) E hlocal
  exact h ((RiemannianSlice.homeomorph G) x) ((RiemannianSlice.homeomorph G) y)

end BryantBlueprint.RoundWorldlineChart
