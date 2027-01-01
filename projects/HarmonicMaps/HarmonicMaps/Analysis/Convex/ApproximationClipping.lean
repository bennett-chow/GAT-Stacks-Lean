/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Convex.ClippedDistance
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Clipping a convex approximation on a smaller ball

The ambient space is a real normed space. Neither finite dimension nor
orthogonal projection is needed; the convex target's inner anchor
is derived from the center's membership in the approximated set. That set need
not be closed or convex. Inward trimming uses a strictly positive auxiliary
error even when the original error is zero, avoiding distance attainment.
The existing convex clipping theorem supplies the forward comparison; the
reverse comparison uses a separate inward displacement and approximation
argument. The radii may agree, and the smaller radius is positive as a
consequence of the nonnegative error and half-radius margin.
-/
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shrink a same-center convex approximation while retaining the same clipped
ball in both terms. No closedness or convexity assumption on `S` is needed. -/
theorem Convex.hausdorffEDist_inter_ball_le_of_approximation
    {C S : Set E} (hC : Convex ℝ C) {x : E} {s R ε : ℝ}
    (hx : x ∈ S) (hsR : s ≤ R)
    (hε : 0 ≤ ε) (hsmall : ε < s / 2)
    (hH : hausdorffEDist (S ∩ ball x R) (C ∩ ball x R) ≤
      ENNReal.ofReal ε) :
    hausdorffEDist (S ∩ ball x s) (C ∩ ball x s) ≤
      ENNReal.ofReal (4 * ε) := by
  have hs : 0 < s := by linarith only [hε, hsmall]
  have hbound (t : ℝ) (hεt : ε < t) (hts : t < s / 2) :
      hausdorffEDist (S ∩ ball x s) (C ∩ ball x s) ≤
        ENNReal.ofReal (4 * t) := by
    have ht0 : 0 < t := hε.trans_lt hεt
    have hHt : hausdorffEDist (S ∩ ball x R) (C ∩ ball x R) <
        ENNReal.ofReal t :=
      hH.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hεt)
    obtain ⟨q, hq, hxq⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (show x ∈ S ∩ ball x R from ⟨hx, mem_ball_self (hs.trans_le hsR)⟩) hHt
    have hqx : dist q x < t := by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht0] at hxq
      rwa [dist_comm]
    have hqinner : q ∈ C ∩ closedBall x (s / 2) :=
      ⟨hq.1, mem_closedBall.mpr (hqx.le.trans (by linarith only [hts, hs]))⟩
    apply hausdorffEDist_le_of_infEDist
    · intro z hz
      obtain ⟨p, hp, hzp⟩ := exists_edist_lt_of_hausdorffEDist_lt
        (show z ∈ S ∩ ball x R from ⟨hz.1, ball_subset_ball hsR hz.2⟩) hHt
      have hzp' : dist z p < t := by
        rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht0] at hzp
      obtain ⟨w, hw, hzw⟩ :=
        hC.exists_mem_inter_ball_dist_le hs hqinner hz.2 hp.1
      apply (infEDist_le_edist_of_mem hw).trans
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hzw, hzp', ht0]
    · intro y hy
      let θ : ℝ := 2 * t / s
      have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
      have hθ1 : θ < 1 := by
        dsimp only [θ]
        apply (div_lt_iff₀ hs).mpr
        linarith only [hts, ht0]
      have hθs : θ * s = 2 * t := div_mul_cancel₀ _ hs.ne'
      have hθt : θ * t ≤ t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ1.le ht0.le
      let w := (1 - θ) • y + θ • q
      have hwP : w ∈ C :=
        hC hy.1 hq.1 (sub_nonneg.mpr hθ1.le) hθ0 (by ring)
      have hwx : dist w x < s - t := by
        have hwrep : w - x = (1 - θ) • (y - x) + θ • (q - x) := by
          dsimp only [w]
          module
        calc
          dist w x = ‖(1 - θ) • (y - x) + θ • (q - x)‖ := by
            rw [dist_eq_norm, hwrep]
          _ ≤ ‖(1 - θ) • (y - x)‖ + ‖θ • (q - x)‖ := norm_add_le _ _
          _ = (1 - θ) * dist y x + θ * dist q x := by
            simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0,
              abs_of_pos (sub_pos.mpr hθ1), dist_eq_norm]
          _ < (1 - θ) * s + θ * t :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy.2 (sub_pos.mpr hθ1))
              (mul_le_mul_of_nonneg_left hqx.le hθ0)
          _ ≤ s - t := by nlinarith only [hθs, hθt]
      have hwR : w ∈ ball x R := by
        change dist w x < R
        linarith only [hwx, ht0, hsR]
      have hrev : hausdorffEDist (C ∩ ball x R) (S ∩ ball x R) <
          ENNReal.ofReal t := by rwa [hausdorffEDist_comm]
      obtain ⟨z, hz, hwz⟩ := exists_edist_lt_of_hausdorffEDist_lt
        (show w ∈ C ∩ ball x R from ⟨hwP, hwR⟩) hrev
      have hwz' : dist w z < t := by
        rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht0] at hwz
      have hzsmall : z ∈ ball x s := by
        have htri := dist_triangle z w x
        rw [dist_comm z w] at htri
        change dist z x < s
        linarith only [htri, hwz', hwx]
      have hyq : dist y q < s + t := by
        have htri := dist_triangle y x q
        rw [dist_comm x q] at htri
        have hyx : dist y x < s := hy.2
        linarith only [htri, hyx, hqx]
      have hyw : dist y w ≤ 3 * t := by
        have hywrep : y - w = θ • (y - q) := by dsimp only [w]; module
        calc
          dist y w = ‖θ • (y - q)‖ := by rw [dist_eq_norm, hywrep]
          _ = θ * dist y q := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0, dist_eq_norm]
          _ ≤ θ * (s + t) := mul_le_mul_of_nonneg_left hyq.le hθ0
          _ ≤ 3 * t := by nlinarith only [hθs, hθt]
      apply (infEDist_le_edist_of_mem (show z ∈ S ∩ ball x s from ⟨hz.1, hzsmall⟩)).trans
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have htri := dist_triangle y w z
      linarith only [htri, hyw, hwz', ht0]
  -- Finiteness follows from one positive auxiliary error, even for ε=0.
  obtain ⟨t₀, hεt₀, ht₀⟩ := exists_between hsmall
  have hfinite : hausdorffEDist (S ∩ ball x s) (C ∩ ball x s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound t₀ hεt₀ ht₀)
  apply (ENNReal.le_ofReal_iff_toReal_le hfinite (by positivity)).mpr
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨t, hεt, ht⟩ := exists_between
    (lt_min hsmall (by linarith only [hb] : ε < b / 4))
  have hts := ht.trans_le (min_le_left _ _)
  have htb := ht.trans_le (min_le_right _ _)
  have ht0 := hε.trans_lt hεt
  have hr := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 4 * t)
    (hbound t hεt hts)
  linarith only [hr, htb]
