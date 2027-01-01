/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

/-!
# Closed variable-radius tubes over a closed set

The centers may form an unbounded closed set. A uniform
upper bound for the continuous radii keeps the witnesses for any convergent
sequence of tube points in one compact ball. No nonnegative-radius assumption
is needed: a negative-radius closed ball is empty.

The annular application uses the actual closed ambient limit range and a
bounded reduced cutoff. This result does not assert regularity, a center
cover, or packing, and it does not replace the ambient range by its truncation.
-/
open Set Metric Filter
open scoped Topology

namespace Metric
variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- The variable closed tube over a closed center set is closed when its
radii are continuous on that set and uniformly bounded above. The center
set need not be bounded, and negative as well as zero radii are allowed. -/
theorem isClosed_biUnion_closedBall_of_continuousOn
    {K : Set X} {ρ : X → ℝ} {b : ℝ}
    (hK : IsClosed K) (hρ : ContinuousOn ρ K) (hbound : ∀ y ∈ K, ρ y ≤ b) :
    IsClosed (⋃ y ∈ K, closedBall y (ρ y)) := by
  classical
  apply IsSeqClosed.isClosed
  intro zs z hzs hz
  have hw : ∀ n : ℕ, ∃ y ∈ K, dist (zs n) y ≤ ρ y := by
    intro n
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hzs n)
    obtain ⟨hyK, hzy⟩ := mem_iUnion.mp hy
    exact ⟨y, hyK, hzy⟩
  choose ys hysK hd using hw
  have hnear : ∀ᶠ n in atTop, zs n ∈ ball z 1 :=
    hz.eventually (ball_mem_nhds z zero_lt_one)
  have hbounded : ∀ᶠ n in atTop, ys n ∈ closedBall z (b + 1) := by
    filter_upwards [hnear] with n hn
    have hdist : dist (zs n) z < 1 := hn
    have htriangle := dist_triangle (ys n) (zs n) z
    rw [dist_comm (ys n) (zs n)] at htriangle
    change dist (ys n) z ≤ b + 1
    linarith only [htriangle, hd n, hbound (ys n) (hysK n), hdist]
  obtain ⟨y, _hyball, s, hs, hys⟩ :=
    (isCompact_closedBall z (b + 1)).tendsto_subseq' hbounded.frequently
  have hyK : y ∈ K := hK.mem_of_tendsto hys
    (Eventually.of_forall fun n => hysK (s n))
  have hysWithin : Tendsto (ys ∘ s) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hys, Eventually.of_forall fun n => hysK (s n)⟩
  have hradii : Tendsto (fun n => ρ (ys (s n))) atTop (𝓝 (ρ y)) :=
    (hρ y hyK).tendsto.comp hysWithin
  have hdist : Tendsto (fun n => dist (zs (s n)) (ys (s n))) atTop
      (𝓝 (dist z y)) := (hz.comp hs.tendsto_atTop).dist hys
  have hzy : dist z y ≤ ρ y :=
    le_of_tendsto_of_tendsto hdist hradii (Eventually.of_forall fun n => hd (s n))
  exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyK, hzy⟩⟩

end Metric

/-!
# Actual nearest query outside a capped raw tube

A proper-space nearest point remains in the original radius-two truncation
when the query is in B1 and within 1/400 of the closed ambient carrier. The
literal raw-tube exclusion then gives the strict original-cutoff query needed
by the same assigned-plane analytic estimate. No openness of the full raw
complement, continuity of the cutoff, or localization conclusion is assumed.
-/

open Set Metric
namespace Metric

/-- Extract a genuine admissible nearest-carrier query from the raw truncated
closed-ball tube. The cap b is arbitrary; the annular application uses 2*10⁻¹⁶. -/
theorem exists_nearest_query_of_notMem_capped_raw_tube
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {K : Set X} {c : X → ℝ} {o a x : X} {b : ℝ}
    (hK : IsClosed K) (hKne : K.Nonempty)
    (ha : a ∈ ball o 1) (hx : x ∈ ball o 1)
    (hc : ∀ y ∈ K ∩ ball a 4, 0 ≤ c y ∧ c y ≤ b)
    (hout : x ∉ ⋃ y ∈ K ∩ ball o 2, closedBall y (min (c y) b / 100))
    (hnear : infDist x K ≤ 1 / 400) :
    let t := infDist x K
    ∃ y ∈ K ∩ ball o 2,
      y ∈ ball a 4 ∧ dist x y = t ∧ 0 < t ∧
      infDist x (K ∩ ball o 2) = t ∧ c y < 100 * t ∧
      0 < 200 * t ∧ 200 * t ≤ 1 / 2 ∧
      ball y (200 * t) ⊆ ball o 2 ∧
      ∀ α : ℝ, α ≤ 1 / 1000 → dist x y + α * (200 * t) < 200 * t := by
  obtain ⟨y, hyK, hdist⟩ := hK.exists_infDist_eq_dist hKne x
  have hxo : dist x o < 1 := hx
  have hao : dist a o < 1 := ha
  have hyo : dist y o ≤ infDist x K + dist x o := by
    have htri := dist_triangle y x o
    rwa [dist_comm y x, ← hdist] at htri
  have hy2 : y ∈ ball o 2 := by
    rw [mem_ball]
    linarith only [hyo, hxo, hnear]
  have hya : y ∈ ball a 4 := by
    have htri := dist_triangle y o a
    rw [dist_comm o a] at htri
    rw [mem_ball]
    have hy2' : dist y o < 2 := hy2
    linarith only [htri, hy2', hao]
  have hcy := hc y ⟨hyK, hya⟩
  have houty : ¬ dist x y ≤ min (c y) b / 100 := by
    intro hh
    exact hout (mem_iUnion₂.mpr ⟨y, ⟨hyK, hy2⟩, hh⟩)
  have hcut : c y / 100 < infDist x K := by
    have hh := lt_of_not_ge houty
    rwa [min_eq_left hcy.2, ← hdist] at hh
  have ht : 0 < infDist x K :=
    (div_nonneg hcy.1 (by norm_num)).trans_lt hcut
  have htruncated : infDist x (K ∩ ball o 2) = infDist x K := by
    apply le_antisymm
    · exact (infDist_le_dist_of_mem (show y ∈ K ∩ ball o 2 from ⟨hyK, hy2⟩)).trans
        hdist.symm.le
    · exact infDist_le_infDist_of_subset inter_subset_left ⟨y, hyK, hy2⟩
  have hq : 0 < 200 * infDist x K := mul_pos (by norm_num) ht
  have hqhalf : 200 * infDist x K ≤ (1 / 2 : ℝ) := by linarith only [hnear]
  have hball : ball y (200 * infDist x K) ⊆ ball o 2 := by
    apply ball_subset_ball'
    linarith only [hyo, hxo, hnear]
  refine ⟨y, ⟨hyK, hy2⟩, hya, hdist.symm, ht, htruncated, ?_,
    hq, hqhalf, hball, ?_⟩
  · linarith only [hcut]
  · intro α hα
    have hprod : α * (200 * infDist x K) ≤ infDist x K / 5 := by
      calc
        α * (200 * infDist x K) ≤ (1 / 1000 : ℝ) * (200 * infDist x K) :=
          mul_le_mul_of_nonneg_right hα hq.le
        _ = infDist x K / 5 := by ring
    rw [← hdist]
    linarith only [hprod, ht]

end Metric
