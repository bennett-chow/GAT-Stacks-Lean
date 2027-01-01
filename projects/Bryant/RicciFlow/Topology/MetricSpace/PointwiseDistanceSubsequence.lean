/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Sequences.CountableCoordinates
import Mathlib.Topology.MetricSpace.Isometry

/-! # Sequential realization of an isometric pointwise ultralimit -/
open Set Filter Metric Topology TopologicalSpace
open scoped Topology
namespace Metric

/-- A single ordinary subsequence realizes a pointwise ultralimit on every
point of a separable metric source if the stage distances tend to its metric. -/
theorem exists_subseq_pointwise_of_distance_limit {X Z : Type*} [MetricSpace X]
    [SeparableSpace X] [MetricSpace Z] {f : ℕ → X → Z} {F : X → Z}
    (hd : ∀ x y, Tendsto (fun n => dist (f n x) (f n y)) atTop (𝓝 (dist x y)))
    (hF : ∀ x, Tendsto (fun n => f n x) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (F x))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ x, Tendsto (fun n => f (κ n) x) atTop (𝓝 (F x)) := by
  have hlim : Tendsto f (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 F) :=
    tendsto_pi_nhds.mpr hF
  have hcluster : MapClusterPt F atTop f :=
    hlim.mapClusterPt.clusterPt.mono (map_mono (Ultrafilter.of_le atTop))
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  obtain ⟨κ, hκ, hκD⟩ := hcluster.exists_subseq_tendsto_on_countable hDc
  have hdist (x y : X) : dist (F x) (F y) = dist x y := tendsto_nhds_unique
    ((hF x).dist (hF y)) ((hd x y).mono_left (Ultrafilter.of_le atTop))
  refine ⟨κ, hκ, fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hDd x) (ε / 4) (by positivity)
  have hsmall : dist x y < ε / 2 := by linarith
  filter_upwards [((hd x y).comp hκ.tendsto_atTop).eventually_lt_const hsmall,
    Metric.tendsto_nhds.mp (hκD y hy) (ε / 4) (by positivity)] with n hn hny
  have htri := dist_triangle4 (f (κ n) x) (f (κ n) y) (F y) (F x)
  rw [hdist, dist_comm y x] at htri
  change dist (f (κ n) x) (f (κ n) y) < ε / 2 at hn
  linarith

end Metric
