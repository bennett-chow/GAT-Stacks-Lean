/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CompactCapture
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.Compact

/-! # Identifying a pointed limit by compact capture and its distances -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Metric

/-- An ultrafilter of points arbitrarily close to a fixed nonempty compact set
converges to a point of that set, even if the ambient space is incomplete. -/
theorem exists_tendsto_of_thickening_of_ultrafilter {Z ι : Type*} [MetricSpace Z]
    (U : Ultrafilter ι) {v : ι → Z} {K : Set Z} (hK : IsCompact K) (hne : K.Nonempty)
    (hnear : ∀ ε > 0, ∀ᶠ n in (U : Filter ι), v n ∈ thickening ε K) :
    ∃ z ∈ K, Tendsto v U (𝓝 z) := by
  classical
  choose x hx hmin using fun n => hK.exists_isMinOn hne
    (continuous_const.dist continuous_id |>.continuousOn : ContinuousOn (dist (v n)) K)
  have hxU : K ∈ U.map x := by
    change ∀ᶠ i in (U : Filter ι), x i ∈ K
    exact Eventually.of_forall hx
  obtain ⟨z,hz,hzU⟩ := hK.ultrafilter_le_nhds' (U.map x) hxU
  refine ⟨z,hz,(show Tendsto x U (𝓝 z) from hzU).congr_dist ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hnear ε hε] with n hn
  obtain ⟨y,hy,hy'⟩ := mem_thickening_iff.mp hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm (x n) (v n)]
  exact (hmin n hy).trans_lt hy'

/-- Asymptotically distance-preserving maps into a common ambient space have a
single isometric limit in the marked target when every source point is tracked
by a compact part of that target. All points converge along one ultrafilter. -/
theorem exists_isometry_of_pointwise_distance_and_compact_capture
    {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {l : Filter ι} [NeBot l] {e : Y → Z} (he : Isometry e) {f : ι → X → Z}
    (hd : ∀ p q : X, Tendsto (fun n => dist (f n p) (f n q)) l (𝓝 (dist p q)))
    (hcap : ∀ x : X, ∃ K : Set Y, IsCompact K ∧ K.Nonempty ∧
      ∀ ε > 0, ∀ᶠ n in l, f n x ∈ thickening ε (e '' K)) :
    ∃ F : X → Y, Isometry F ∧ ∀ x, Tendsto (fun n => f n x) (Ultrafilter.of l) (𝓝 (e (F x))) := by
  classical
  let U := Ultrafilter.of l
  have hloc (x : X) : ∃ y : Y, Tendsto (fun n => f n x) U (𝓝 (e y)) := by
    obtain ⟨K,hK,hne,hnear⟩ := hcap x
    obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := exists_tendsto_of_thickening_of_ultrafilter U
      (hK.image he.continuous) (hne.image e) (fun ε hε => (Ultrafilter.of_le l) (hnear ε hε))
    exact ⟨y,hy⟩
  choose F hF using hloc
  refine ⟨F,Isometry.of_dist_eq (fun p q => ?_),hF⟩
  exact (he.dist_eq _ _).symm.trans (tendsto_nhds_unique ((hF p).dist (hF q))
    ((hd p q).mono_left (Ultrafilter.of_le l)))

end Metric
