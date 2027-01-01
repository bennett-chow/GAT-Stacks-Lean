/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.RemoteProjection

/-!
# Pulling directional poles through a based Gromov–Hausdorff approximation

A single approximation supplies all the remote poles as well as compatible
directional coordinates on the original source ball. The target can have a
singular or collapsed transverse factor.
-/

noncomputable section

open Set Metric WithLp
open scoped InnerProductSpace

namespace Metric

variable {X E Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [PseudoMetricSpace Y]

/-- Long opposite source poles with small center excess and an actual
uniform distance approximation of the specified Euclidean coordinate. -/
theorem exists_remote_poles_of_product_approximation (p : X) (y₀ : Y) {S d L R : ℝ}
    (hS : 0 < S) (hL : 0 < L) (hLS : L < S - d) (hRL : 2 * (R + d) ≤ L)
    (F : ball p S → WithLp 2 (E × Y)) (hp : F ⟨p, mem_ball_self hS⟩ = toLp 2 (0, y₀))
    (hdist : ∀ x y, |dist (F x) (F y) - dist x y| ≤ d)
    (hdense : ∀ z ∈ ball (toLp 2 (0, y₀)) (S - d), ∃ x, dist (F x) z ≤ d)
    (v : E) (hv : ‖v‖ = 1) :
    ∃ a b : ball p S,
      L - 2 * d ≤ dist p a ∧ L - 2 * d ≤ dist p b ∧
      dist a.val p + dist b.val p - dist a.val b.val ≤ 7 * d ∧
      ∀ x : ball p S, dist x.val p ≤ R →
        |(dist a.val x.val - dist a.val p) - ⟪v, (F x).fst⟫_ℝ| ≤ 4 * d + (R + d) ^ 2 / L := by
  let o : ball p S := ⟨p, mem_ball_self hS⟩
  let q : WithLp 2 (E × Y) := toLp 2 (0, y₀)
  let w (t : ℝ) : WithLp 2 (E × Y) := toLp 2 (t • v, y₀)
  have haxis (t s : ℝ) : dist (w t) (w s) = |t - s| := by
    rw [dist_toLp_same_transverse, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one,
      Real.norm_eq_abs]
  have hbase (t : ℝ) : dist (w t) q = |t| := by
    simpa only [w, zero_smul, sub_zero, q] using haxis t 0
  have hminus : dist (w (-L)) q = L := by rw [hbase, abs_neg, abs_of_pos hL]
  have hplus : dist (w L) q = L := by rw [hbase, abs_of_pos hL]
  obtain ⟨a, ha⟩ := hdense (w (-L)) (mem_ball.mpr (hminus.trans_lt hLS))
  obtain ⟨b, hb⟩ := hdense (w L) (mem_ball.mpr (hplus.trans_lt hLS))
  have hclose (c x : ball p S) (z : WithLp 2 (E × Y)) (hc : dist (F c) z ≤ d) :
      |dist c.val x.val - dist (F x) z| ≤ 2 * d := by
    have h1 := hdist x c
    have h2 := abs_dist_sub_le (F c) z (F x)
    rw [dist_comm (F c) (F x), dist_comm z (F x)] at h2
    have h3 : dist x c = dist c.val x.val := dist_comm _ _
    rw [h3] at h1
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    obtain ⟨h2l, h2r⟩ := abs_le.mp (h2.trans hc)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdA := hclose a o _ ha
  have hdB := hclose b o _ hb
  change |dist a.val p - dist (F ⟨p, _⟩) (w (-L))| ≤ _ at hdA
  change |dist b.val p - dist (F ⟨p, _⟩) (w L)| ≤ _ at hdB
  rw [hp, dist_comm (toLp 2 (0, y₀)) (w (-L)), hminus] at hdA
  rw [hp, dist_comm (toLp 2 (0, y₀)) (w L), hplus] at hdB
  have hab : 2 * L ≤ dist a.val b.val + 3 * d := by
    have h := dist_triangle4 (w (-L)) (F a) (F b) (w L)
    rw [haxis, dist_comm (w (-L)) (F a), abs_of_nonpos (by linarith : -L - L ≤ 0)] at h
    have habd : dist (F a) (F b) - dist a.val b.val ≤ d := (abs_le.mp (hdist a b)).2
    linarith
  obtain ⟨hal, har⟩ := abs_le.mp hdA
  obtain ⟨hbl, hbr⟩ := abs_le.mp hdB
  refine ⟨a, b, by rw [dist_comm]; linarith, by rw [dist_comm]; linarith, by linarith, ?_⟩
  intro x hx
  have hxo := (abs_le.mp (hdist x o)).2
  change dist (F x) (F ⟨p, _⟩) - dist x.val p ≤ d at hxo
  rw [hp] at hxo
  have hproj := abs_remote_distance_sub_projection_le v hv y₀ (F x) hL hRL (by linarith)
  have hdax := abs_le.mp (hclose a x _ ha)
  obtain ⟨hl, hr⟩ := abs_le.mp hproj
  change -( (R + d) ^ 2 / L) ≤ dist (F x) (w (-L)) - L - ⟪v, (F x).fst⟫_ℝ at hl
  change dist (F x) (w (-L)) - L - ⟪v, (F x).fst⟫_ℝ ≤ _ at hr
  exact abs_le.mpr ⟨by linarith [hdax.1], by linarith [hdax.2]⟩

end Metric
