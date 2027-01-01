/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Varying the center and radius of a clipped star-convex set

An inner star center permits inward interpolation without losing an open-ball
margin. No closedness, boundedness, dimension, or nonemptiness is assumed.
-/
open Set Metric
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem StarConvex.hausdorffEDist_inter_ball_le_of_le
    {S : Set E} {q x : E} (hS : StarConvex ℝ q S)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hq : dist q x ≤ r / 2) :
    hausdorffEDist (S ∩ ball x r) (S ∩ ball x R) ≤ ENNReal.ofReal (3 * (R - r)) := by
  apply hausdorffEDist_le_of_mem_edist
  · intro y hy
    exact ⟨y, ⟨hy.1, ball_subset_ball hrR hy.2⟩, by simp⟩
  · intro y hy
    let d := dist q x
    let t := (r - d) / (R - d)
    have hd : 0 ≤ d := dist_nonneg
    have hdr : d ≤ r / 2 := hq
    have hden : 0 < R - d := by linarith
    have ht : 0 < t := div_pos (by linarith) hden
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have htd : t * (R - d) = r - d := div_mul_cancel₀ _ hden.ne'
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    let z := q + t • (y - q)
    have hzS : z ∈ S := hS.add_smul_sub_mem hy.1 ht.le ht1
    have hzy : z - x = (1 - t) • (q - x) + t • (y - x) := by
      dsimp only [z]
      module
    have hzball : z ∈ ball x r := by
      have hyR : dist y x < R := hy.2
      rw [mem_ball, dist_eq_norm, hzy]
      calc
        _ ≤ ‖(1 - t) • (q - x)‖ + ‖t • (y - x)‖ := norm_add_le _ _
        _ = (1 - t) * d + t * dist y x := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t,
            abs_of_nonneg ht.le, d, dist_eq_norm]
        _ < (1 - t) * d + t * R :=
          add_lt_add_right (mul_lt_mul_of_pos_left hyR ht) _
        _ = r := by nlinarith [htd]
    have hdist : dist y z = (1 - t) * dist y q := by
      have he : y - z = (1 - t) • (y - q) := by dsimp only [z]; module
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t,
        dist_eq_norm]
    have hyq : dist y q ≤ R + d := by
      have htri := dist_triangle y x q
      have hyR : dist y x < R := hy.2
      rw [dist_comm x q] at htri
      dsimp only [d]
      linarith
    have hbase : (1 - t) * (R - d) = R - r := by nlinarith [htd]
    have hfactor : R + d ≤ 3 * (R - d) := by linarith
    have hbound : dist y z ≤ 3 * (R - r) := by
      calc
        _ ≤ (1 - t) * (R + d) := by rw [hdist]; exact mul_le_mul_of_nonneg_left hyq h1t
        _ ≤ (1 - t) * (3 * (R - d)) := mul_le_mul_of_nonneg_left hfactor h1t
        _ = 3 * (R - r) := by nlinarith [hbase]
    refine ⟨z, ⟨hzS, hzball⟩, ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hbound

/-- Changing the clipping radius of a star-convex set costs at most three times
the radius change, provided the star center remains in both closed half balls.
The clipped balls themselves are open, including when the two radii agree. -/
theorem StarConvex.hausdorffEDist_inter_ball_le
    {S : Set E} {q x : E} (hS : StarConvex ℝ q S)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : dist q x ≤ min r s / 2) :
    hausdorffEDist (S ∩ ball x r) (S ∩ ball x s) ≤ ENNReal.ofReal (3 * |r - s|) := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs] at hq
    simpa only [abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub] using
      hS.hausdorffEDist_inter_ball_le_of_le hr hrs hq
  · rw [min_eq_right hsr] at hq
    rw [hausdorffEDist_comm]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hsr)] using
      hS.hausdorffEDist_inter_ball_le_of_le hs hsr hq

/-- Two fixed star-convex sets have a continuous extended Hausdorff distance
when clipped by balls whose half radii contain both star centers. -/
theorem StarConvex.continuousOn_hausdorffEDist_inter_ball
    {S T : Set E} {qS qT x : E} (hS : StarConvex ℝ qS S) (hT : StarConvex ℝ qT T) :
    ContinuousOn (fun r : ℝ => hausdorffEDist (S ∩ ball x r) (T ∩ ball x r))
      (Ioi (2 * max (dist qS x) (dist qT x))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_of_le_add_edist 6 (by norm_num)
  intro r s
  have hr : 2 * max (dist qS x) (dist qT x) < (r : ℝ) := r.property
  have hs : 2 * max (dist qS x) (dist qT x) < (s : ℝ) := s.property
  have hr0 : 0 < (r : ℝ) := by
    have := dist_nonneg (x := qS) (y := x)
    have := le_max_left (dist qS x) (dist qT x)
    linarith
  have hs0 : 0 < (s : ℝ) := by
    have := dist_nonneg (x := qS) (y := x)
    have := le_max_left (dist qS x) (dist qT x)
    linarith
  have hqS : dist qS x ≤ min (r : ℝ) (s : ℝ) / 2 := by
    have h := le_max_left (dist qS x) (dist qT x)
    have hmin : 2 * dist qS x ≤ min (r : ℝ) (s : ℝ) :=
      le_min (by linarith) (by linarith)
    linarith
  have hqT : dist qT x ≤ min (r : ℝ) (s : ℝ) / 2 := by
    have h := le_max_right (dist qS x) (dist qT x)
    have hmin : 2 * dist qT x ≤ min (r : ℝ) (s : ℝ) :=
      le_min (by linarith) (by linarith)
    linarith
  have hleft := hS.hausdorffEDist_inter_ball_le hr0 hs0 hqS
  have hright := hT.hausdorffEDist_inter_ball_le hr0 hs0 hqT
  rw [hausdorffEDist_comm] at hright
  calc
    hausdorffEDist (S ∩ ball x (r : ℝ)) (T ∩ ball x (r : ℝ)) ≤
        hausdorffEDist (S ∩ ball x (r : ℝ)) (S ∩ ball x (s : ℝ)) +
          hausdorffEDist (S ∩ ball x (s : ℝ)) (T ∩ ball x (r : ℝ)) :=
      hausdorffEDist_triangle
    _ ≤ ENNReal.ofReal (3 * |(r : ℝ) - (s : ℝ)|) +
        (hausdorffEDist (S ∩ ball x (s : ℝ)) (T ∩ ball x (s : ℝ)) +
          ENNReal.ofReal (3 * |(r : ℝ) - (s : ℝ)|)) :=
      add_le_add hleft (hausdorffEDist_triangle.trans (add_le_add_right hright _))
    _ = hausdorffEDist (S ∩ ball x (s : ℝ)) (T ∩ ball x (s : ℝ)) +
        6 * edist r s := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
      ring


section Clipping
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Moving both the center and radius of a clipped star-convex set costs at
most three times the sum of their changes, when the star center remains in
both closed half balls. No closedness or dimension hypothesis is needed. -/
theorem StarConvex.hausdorffEDist_inter_ball_le_of_center_change
    {S : Set E} {q x y : E} (hS : StarConvex ℝ q S)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hqx : dist q x ≤ r / 2) (hqy : dist q y ≤ s / 2) :
    hausdorffEDist (S ∩ ball x r) (S ∩ ball y s) ≤
      ENNReal.ofReal (3 * (|r - s| + dist x y)) := by
  have hdir (x y : E) (r s : ℝ) (hs : 0 < s) (hqy : dist q y ≤ s / 2)
      (z : E) (hz : z ∈ S ∩ ball x r) :
      infEDist z (S ∩ ball y s) ≤ ENNReal.ofReal (3 * (|r - s| + dist x y)) := by
    let R := max s (r + dist x y)
    have hsR : s ≤ R := le_max_left _ _
    have hR : 0 < R := hs.trans_le hsR
    have hzR : z ∈ S ∩ ball y R := by
      refine ⟨hz.1, ?_⟩
      have hzxy := dist_triangle z x y
      have hzxr : dist z x < r := hz.2
      have hright : r + dist x y ≤ R := le_max_right _ _
      change dist z y < R
      linarith
    have hcost : |R - s| ≤ |r - s| + dist x y := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsR)]
      have hRle : R ≤ s + (|r - s| + dist x y) := by
        apply max_le
        · linarith [abs_nonneg (r - s), dist_nonneg (x := x) (y := y)]
        · linarith [le_abs_self (r - s)]
      linarith
    have hclip := hS.hausdorffEDist_inter_ball_le hR hs
      (show dist q y ≤ min R s / 2 by rwa [min_eq_right hsR])
    exact (infEDist_le_hausdorffEDist_of_mem hzR).trans
      (hclip.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  apply hausdorffEDist_le_of_infEDist
  · exact hdir x y r s hs hqy
  · intro z hz
    simpa only [abs_sub_comm s r, dist_comm y x] using hdir y x s r hr hqx z hz

/-- Hausdorff distance of two fixed clipped star-convex sets is jointly
continuous in center and radius while both star centers remain strictly
inside the half ball. Infinite values and empty sets are retained. -/
theorem StarConvex.continuousOn_hausdorffEDist_inter_moving_ball
    {S T : Set E} {qS qT : E} (hS : StarConvex ℝ qS S) (hT : StarConvex ℝ qT T) :
    ContinuousOn (fun p : E × ℝ =>
      hausdorffEDist (S ∩ ball p.1 p.2) (T ∩ ball p.1 p.2))
      {p | 2 * max (dist qS p.1) (dist qT p.1) < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_of_le_add_edist 12 (by norm_num)
  intro p q
  have hp : 2 * max (dist qS p.val.1) (dist qT p.val.1) < p.val.2 := p.property
  have hq : 2 * max (dist qS q.val.1) (dist qT q.val.1) < q.val.2 := q.property
  have hp0 : 0 < p.val.2 := by
    have := dist_nonneg (x := qS) (y := p.val.1)
    have := le_max_left (dist qS p.val.1) (dist qT p.val.1)
    linarith
  have hq0 : 0 < q.val.2 := by
    have := dist_nonneg (x := qS) (y := q.val.1)
    have := le_max_left (dist qS q.val.1) (dist qT q.val.1)
    linarith
  have hpS : dist qS p.val.1 ≤ p.val.2 / 2 := by
    linarith [le_max_left (dist qS p.val.1) (dist qT p.val.1)]
  have hpT : dist qT p.val.1 ≤ p.val.2 / 2 := by
    linarith [le_max_right (dist qS p.val.1) (dist qT p.val.1)]
  have hqS : dist qS q.val.1 ≤ q.val.2 / 2 := by
    linarith [le_max_left (dist qS q.val.1) (dist qT q.val.1)]
  have hqT : dist qT q.val.1 ≤ q.val.2 / 2 := by
    linarith [le_max_right (dist qS q.val.1) (dist qT q.val.1)]
  have hcost : ENNReal.ofReal
      (3 * (|p.val.2 - q.val.2| + dist p.val.1 q.val.1)) ≤ 6 * edist p q := by
    have hfst : dist p.val.1 q.val.1 ≤ dist p q := by
      change dist p.val.1 q.val.1 ≤ max (dist p.val.1 q.val.1) (dist p.val.2 q.val.2)
      exact le_max_left _ _
    have hsnd : |p.val.2 - q.val.2| ≤ dist p q := by
      change |p.val.2 - q.val.2| ≤ max (dist p.val.1 q.val.1) (dist p.val.2 q.val.2)
      rw [← Real.dist_eq]
      exact le_max_right _ _
    rw [edist_dist]
    calc
      ENNReal.ofReal (3 * (|p.val.2 - q.val.2| + dist p.val.1 q.val.1)) ≤
          ENNReal.ofReal (6 * dist p q) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 6 * ENNReal.ofReal (dist p q) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num
  have hleft := (hS.hausdorffEDist_inter_ball_le_of_center_change hp0 hq0 hpS hqS).trans hcost
  have hright := (hT.hausdorffEDist_inter_ball_le_of_center_change hp0 hq0 hpT hqT).trans hcost
  rw [hausdorffEDist_comm] at hright
  calc
    hausdorffEDist (S ∩ ball p.val.1 p.val.2) (T ∩ ball p.val.1 p.val.2) ≤
        hausdorffEDist (S ∩ ball p.val.1 p.val.2) (S ∩ ball q.val.1 q.val.2) +
          hausdorffEDist (S ∩ ball q.val.1 q.val.2) (T ∩ ball p.val.1 p.val.2) :=
      hausdorffEDist_triangle
    _ ≤ 6 * edist p q +
        (hausdorffEDist (S ∩ ball q.val.1 q.val.2) (T ∩ ball q.val.1 q.val.2) +
          6 * edist p q) :=
      add_le_add hleft (hausdorffEDist_triangle.trans (add_le_add_right hright _))
    _ = hausdorffEDist (S ∩ ball q.val.1 q.val.2) (T ∩ ball q.val.1 q.val.2) +
        12 * edist p q := by ring

end Clipping
