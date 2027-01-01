/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.LocalHolder

/-! # Compact extensions of local Hölder data and first jets -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] {c : E} {r R : ℝ} {α : ℝ≥0}

omit [NormedSpace ℝ E] in
theorem exists_holderWith_of_support_gap {f : E → F} (hf : Continuous f)
    (hS : tsupport f ⊆ closedBall c r) (hr : r < R) {C : ℝ≥0}
    (hC : HolderOnWith C α f (ball c R)) : ∃ D, HolderWith D α f := by
  have hfc : HasCompactSupport f := (isCompact_closedBall c r).of_isClosed_subset
    (isClosed_tsupport _) hS
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  let d := R - r
  have hd : 0 < d := sub_pos.mpr hr
  have hp : 0 < d ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  let K := Real.toNNReal ((2 * M) / d ^ (α : ℝ))
  refine ⟨max C K, holderWith_iff_dist_bound.mpr fun x y => ?_⟩
  have hclose (x y : E) (hx : f x ≠ 0) (hxy : dist x y < d) : y ∈ ball c R := by
    have hxs := mem_closedBall.mp (hS (subset_tsupport f (show x ∈ Function.support f from hx)))
    exact mem_ball.mpr (by linarith [dist_triangle_left y c x, dist_comm x y])
  by_cases hxy : dist x y < d
  · by_cases hx : f x = 0
    · by_cases hy : f y = 0
      · rw [hx, hy, dist_self]; positivity
      · exact (hC.dist_le (hclose y x hy (dist_comm x y ▸ hxy))
          (hclose y y hy (by simpa using hd))).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C K) (by positivity))
    · exact (hC.dist_le (hclose x x hx (by simpa using hd)) (hclose x y hx hxy)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C K) (by positivity))
  · have hb : 2 * M ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
      have h0 : 2 * M ≤ (K : ℝ) * d ^ (α : ℝ) := (div_le_iff₀ hp).mp (Real.le_coe_toNNReal _)
      exact h0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (le_of_not_gt hxy)
        α.coe_nonneg) K.coe_nonneg)
    exact (dist_le_norm_add_norm ..).trans ((by linarith [hM x, hM y] :
      ‖f x‖ + ‖f y‖ ≤ 2 * M).trans (hb.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right C K) (by positivity))))

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem exists_holderOnWith_smul_of_bounded [NormedSpace ℝ F] {s : Set E} {a : E → ℝ} {f : E → F}
    {C D M N : ℝ≥0} (ha : HolderOnWith C α a s) (hf : HolderOnWith D α f s)
    (hM : ∀ x ∈ s, ‖a x‖ ≤ M) (hN : ∀ x ∈ s, ‖f x‖ ≤ N) :
    ∃ K, HolderOnWith K α (fun x => a x • f x) s := by
  refine ⟨M * D + N * C, HolderWith.restrict_iff.mp ?_⟩
  exact holderWith_smul_of_norm_le (HolderWith.restrict_iff.mpr ha) (HolderWith.restrict_iff.mpr hf)
    (fun x => hM _ x.property) (fun x => hN _ x.property)

omit [ProperSpace E] in
theorem cutoff_contDiff_of_local {χ f : E → ℝ} {U : Set E} (hU : IsOpen U) {k : WithTop ℕ∞}
    (hχ : ContDiff ℝ k χ) (hs : tsupport χ ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have h0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h0] with y hy
    simp [show χ y = 0 from hy]

theorem cutoff_exists_holderWith_of_local {χ f : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ closedBall c r) (hr : r < R) (hf : ContinuousOn f (closedBall c R))
    (hα : α ≤ 1) {C : ℝ≥0} (hH : HolderOnWith C α f (ball c R)) :
    ∃ K, HolderWith K α (fun x => χ x * f x) := by
  have hc : HasCompactSupport χ := (isCompact_closedBall c r).of_isClosed_subset
    (isClosed_tsupport _) hs
  have hf' : ContDiffOn ℝ 0 f (ball c R) := contDiffOn_zero.mpr (hf.mono ball_subset_closedBall)
  have hcf := cutoff_contDiff_of_local isOpen_ball (hχ.of_le (by simp) : ContDiff ℝ 0 χ)
    (hs.trans (closedBall_subset_ball hr)) hf'
  obtain ⟨M, K, hm, hk⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (hχ.of_le (by simp)) hc hα
  obtain ⟨N, hN⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf
  obtain ⟨K', h'⟩ := exists_holderOnWith_smul_of_bounded (hk.holderOnWith (ball c R)) hH
    (fun x _ => hm x) (fun x hx =>
      (hN x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal N))
  exact exists_holderWith_of_support_gap hcf.continuous (tsupport_mul_subset_left.trans hs) hr h'

end DifferentialGeometry.HarmonicRadius
