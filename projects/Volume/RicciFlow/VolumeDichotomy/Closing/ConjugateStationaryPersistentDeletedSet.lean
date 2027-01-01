/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryRegularDeletedSet

/-! # The exact persistent dimension-defect set is closed in the soliton base -/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- The native fixed-dimension regular stratum is open; no chart-independence
or propagation of regularity between times is used. -/
theorem native_local_dimension_stratum_isOpen
    {I : Set ℝ} (F : MetricFlow I) (n : ℕ) :
    IsOpen {x : F.SpaceTime | F.HasLocalDimension x n} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨φ, dim, time, point⟩
  have continuousTime : Continuous fun z : F.SpaceTime => z.time :=
    continuous_induced_rng.2 F.continuous_time
  let T : Set I := interior ((↑) ⁻¹' φ.times)
  have member : ∀ z : F.SpaceTime, z.time ∈ T ↔ φ.times ∈ 𝓝[I] (z.time : ℝ) :=
    fun z => by rw [mem_interior_iff_mem_nhds, preimage_coe_mem_nhds_subtype]
  have openW : IsOpen (range φ.toSpaceTime ∩ (fun z : F.SpaceTime => z.time) ⁻¹' T) :=
    φ.isOpen_range_toSpaceTime.inter (isOpen_interior.preimage continuousTime)
  refine Filter.mem_of_superset (openW.mem_nhds ⟨point, (member x).2 time⟩) ?_
  intro y hy
  exact ⟨φ, dim, (member y).1 hy.2, hy.1⟩

/-- This is exactly the set that fails dimension `n` at EVERY selected time.
Its complement consists of points regular at SOME selected time; this theorem
does not assert regularity at every time or at a prescribed reference time. -/
theorem soliton_persistent_dimension_defect_isClosed
    {I : Set ℝ} {F : MetricFlow I} {μ : F.ConjugateHeatFlow}
    {hI : IsSolitonTimes I} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI F μ X) (B : Set I)
    (left : ∀ t ∈ B, IsLeftAccumulationTime I t) (n : ℕ) :
    IsClosed {x : X | ∀ t ∈ B, ¬ F.HasLocalDimension ⟨t, S.phiInv t x⟩ n} := by
  have continuousInv (t : I) : Continuous (S.phiInv t) := by
    let : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
    exact (S.slice t).symm.continuous.comp (ScaledMetric.homeomorph (solitonScale t) X).continuous
  have same : {x : X | ∀ t ∈ B, ¬ F.HasLocalDimension ⟨t, S.phiInv t x⟩ n} =
      ⋂ t ∈ B, {x : X | ¬ F.HasLocalDimension ⟨t, S.phiInv t x⟩ n} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
  rw [same]
  refine isClosed_iInter fun t => isClosed_iInter fun ht => ?_
  exact ((native_local_dimension_stratum_isOpen F n).preimage
    ((F.continuous_sliceInclusion t (left t ht)).comp (continuousInv t))).isClosed_compl

end RicciFlow.VolumeDichotomy.Closing
