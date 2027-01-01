/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SimultaneousBlowdownWindows

/-! # Compatibility of the extracted measured windows at the singleton vertex -/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
universe u
namespace Bamler.MetricFlowPair

/-- Changing the ambient domain to itself leaves precisely the same actual
slices, measures and kernels, including at every specified comparison time. -/
def restrictSelfIsometry {I : Set ℝ} (P : MetricFlowPair.{u} I) :
    (P.restrict Subset.rfl).AEIsometry P where
  times := P.times
  subset_left _ h := ⟨P.subset h, h⟩
  subset_right := Subset.rfl
  null_left := measure_mono_null (fun _ h => h.2 h.1.2 |> False.elim) (measure_empty)
  null_right := by simp
  iso := FlowIsometry.refl P.flow
  map_probability t := by
    change (P.conjugate.probability t : Measure (P.flow.Slice t)).map id = _
    exact Measure.map_id

end Bamler.MetricFlowPair
namespace BryantBlueprint.SphericalEnd

/-- Any limit on a larger compact window describes the same measured
flow as the smaller-window limit, with the vertex retained in the isometry. -/
theorem compatible_blowdownWindow_limits {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (ht : Iic (t : ℝ) ⊆ I) (x : F.Slice t)
    (l : ℕ → ℝ≥0) [∀ i, NeZero (l i)] {k m : ℕ} (hkm : k ≤ m)
    (Q : MetricFlowPair.{u} (blowdownWindow k)) (R : MetricFlowPair.{u} (blowdownWindow m))
    (hQ : Q.HasSingletonSlice 0) (hR : R.HasSingletonSlice 0)
    (hq : Tendsto (fun i => fDistance
      (actualBlowdownPair F t ht (l i) x ((k : ℝ) + 1)) Q ∅) atTop (𝓝 0))
    (hr : Tendsto (fun i => fDistance
      (actualBlowdownPair F t ht (l i) x ((m : ℝ) + 1)) R ∅) atTop (𝓝 0)) :
    Q.IsAEIsometricOn (R.restrict (monotone_blowdownWindow hkm)) {0} := by
  have hk : blowdownWindow k ⊆ blowdownWindow m := monotone_blowdownWindow hkm
  let U := R.restrict hk
  have hu : Tendsto (fun i => fDistance
      (actualBlowdownPair F t ht (l i) x ((k : ℝ) + 1)) U ∅) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le)
    intro i
    have h := fDistance_restrict_le_of_subset (F.rescaledPointedPair t x (l i)) R
      (closedWindow_subset_rescaled_past t ht (l i) ((m : ℝ)+1)) Subset.rfl hk measurableSet_Icc ∅
    simpa only [empty_inter] using
      h.trans_eq ((restrictSelfIsometry R).fDistance_eq_right (empty_subset _) _)
  have hzero : fDistance Q U ∅ = 0 := by
    have hr0 := hq.add hu
    rw [zero_add] at hr0
    apply bot_unique
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hr0
    intro i
    rw [fDistance_comm (actualBlowdownPair F t ht (l i) x ((k : ℝ) + 1)) Q]
    exact fDistance_triangle Q _ U ∅
  have hU : U.HasSingletonSlice 0 :=
    ⟨⟨(show (0:ℝ) ∈ blowdownWindow k from ⟨by exact neg_nonpos.mpr (by positivity), le_rfl⟩),
      hR.1⟩, hR.2⟩
  exact isAEIsometricOn_of_fDistance_eq_zero Q U
    ((fDistance_singleton_of_hasSingletonSlice Q U hQ hU).trans hzero)

end BryantBlueprint.SphericalEnd
