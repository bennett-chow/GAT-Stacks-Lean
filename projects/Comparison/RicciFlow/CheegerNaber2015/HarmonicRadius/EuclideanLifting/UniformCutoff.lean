/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FirstJetCutoff
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.SourceBounds

/-! # Uniform extension of first jets from a common Euclidean coordinate ball -/

noncomputable section
open Set Metric Filter
open scoped ContDiff NNReal Topology
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {c : E} {r R : ℝ} {α : ℝ≥0}

omit [NormedSpace ℝ E] in
theorem uniformHolderBound_of_support_gap {f : T → E → F} {M C : ℝ≥0}
    (hM : ∀ s x, ‖f s x‖ ≤ M) (hs : ∀ s, tsupport (f s) ⊆ closedBall c r) (hr : r < R)
    (hH : ∀ s, HolderOnWith C α (f s) (ball c R)) : UniformHolderBound α f := by
  let d := R - r
  have hd : 0 < d := sub_pos.mpr hr
  have hp : 0 < d ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  let K := Real.toNNReal ((2 * M) / d ^ (α : ℝ))
  refine ⟨M, max C K, hM, fun s => holderWith_iff_dist_bound.mpr fun x y => ?_⟩
  have hclose (x y : E) (hx : f s x ≠ 0) (hxy : dist x y < d) : y ∈ ball c R := by
    have hxs := mem_closedBall.mp
      (hs s (subset_tsupport _ (show x ∈ Function.support (f s) from hx)))
    exact mem_ball.mpr (by linarith [dist_triangle_left y c x, dist_comm x y])
  by_cases hxy : dist x y < d
  · by_cases hx : f s x = 0
    · by_cases hy : f s y = 0
      · rw [hx, hy, dist_self]; positivity
      · exact ((hH s).dist_le (hclose y x hy (dist_comm x y ▸ hxy))
          (hclose y y hy (by simpa using hd))).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C K) (by positivity))
    · exact ((hH s).dist_le (hclose x x hx (by simpa using hd)) (hclose x y hx hxy)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C K) (by positivity))
  · have hb : 2 * M ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
      have h0 : 2 * M ≤ (K : ℝ) * d ^ (α : ℝ) := (div_le_iff₀ hp).mp (Real.le_coe_toNNReal _)
      exact h0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (le_of_not_gt hxy)
        α.coe_nonneg) K.coe_nonneg)
    exact (dist_le_norm_add_norm ..).trans ((by linarith [hM s x, hM s y] :
      ‖f s x‖ + ‖f s y‖ ≤ 2 * M).trans (hb.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right C K) (by positivity))))

variable [FiniteDimensional ℝ E]

theorem exists_uniform_firstJet_extension {f : T → E → ℝ} (hR : 0 < R)
    (hs : ∀ s, ContDiffOn ℝ ∞ (f s) (ball c R)) {M J : ℝ≥0}
    (hb : ∀ s x, x ∈ ball c R → |f s x| ≤ M)
    (hd : ∀ s x, x ∈ ball c R → ‖fderiv ℝ (f s) x‖ ≤ J)
    (hα : α ≤ 1) {C : ℝ≥0} (hH : ∀ s, HolderOnWith C α (fderiv ℝ (f s)) (ball c R)) :
    ∃ (v : T → E → ℝ) (t : ℝ), 0 < t ∧ t < R ∧ (∀ s, EqOn (v s) (f s) (ball c t)) ∧
      (∀ s, ContDiff ℝ ∞ (v s)) ∧ (∀ s, HasCompactSupport (v s)) ∧
        UniformHolderBound α v ∧ UniformHolderBound α (fun s => fderiv ℝ (v s)) := by
  let χ : ContDiffBump c := ⟨R / 3, R / 2, by positivity, by linarith⟩
  have hχsm : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  let v (s : T) (x : E) := χ x * f s x
  have hrad : χ.rOut < R := by dsimp [χ]; linarith
  have hsub : tsupport χ ⊆ ball c R := χ.tsupport_eq ▸ closedBall_subset_ball hrad
  have hvs s : tsupport (v s) ⊆ tsupport χ := tsupport_mul_subset_left
  have hvc s : HasCompactSupport (v s) := χ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) (hvs s)
  have hsm s : ContDiff ℝ ∞ (v s) := cutoff_contDiff_of_local isOpen_ball χ.contDiff hsub (hs s)
  obtain ⟨N, D, hn, hD⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (hχsm.fderiv_right (m := 1) (by simp)) (χ.hasCompactSupport.fderiv ℝ) hα
  obtain ⟨P, Kχ, hp, hχ⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (χ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) χ.hasCompactSupport hα
  have hvb (s : T) (x : E) : ‖v s x‖ ≤ P * M := by
    by_cases hx : x ∈ ball c R
    · exact (norm_mul_le ..).trans (mul_le_mul (hp x) (hb s x hx) (norm_nonneg _) P.coe_nonneg)
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hsub (hvs s hh))), norm_zero]
      positivity
  have hder s x (hx : x ∈ ball c R) : fderiv ℝ (v s) x =
      χ x • fderiv ℝ (f s) x + (f s x) • fderiv ℝ (χ : E → ℝ) x :=
    fderiv_fun_mul (hχsm.differentiable (by simp) x)
      (((hs s).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
  have hDb s x : ‖fderiv ℝ (v s) x‖ ≤ P * J + M * N := by
    by_cases hx : x ∈ ball c R
    · rw [hder s x hx]
      exact (norm_add_le ..).trans (add_le_add ((norm_smul_le ..).trans
        (mul_le_mul (hp x) (hd s x hx) (norm_nonneg _) P.coe_nonneg)) ((norm_smul_le ..).trans
          (mul_le_mul (hb s x hx) (hn x) (norm_nonneg _) M.coe_nonneg)))
    · rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hsub (hvs s hh))), norm_zero]
      positivity
  have hLip (s : T) := (convex_ball c R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => ((hs s).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    (fun x hx => (show ‖fderiv ℝ (f s) x‖₊ ≤ J from hd s x hx))
  let K := J * 1 ^ ((1 : ℝ≥0) - α : ℝ) + 2 * M / 1 ^ (α : ℝ)
  have hK (s : T) : HolderWith K α ((ball c R).domRestrict (f s)) :=
    holderWith_restrict_of_norm_le_of_lipschitzOnWith (by norm_num : (0 : ℝ≥0) < 1) hα
      (hb s) (hLip s)
  refine ⟨v, χ.rIn, χ.rIn_pos, χ.rIn_lt_rOut.trans hrad, fun s x hx => ?_, hsm, hvc, ?_, ?_⟩
  · simp only [v, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  · exact ⟨P * M, _, hvb, fun s => holderWith_of_hasFDerivAt_of_norm_le
      (M := P * M) (N := P * J + M * N) (zero_le (a := α)) hα
      (fun x => ((hsm s).differentiable (by simp) x).hasFDerivAt) (hvb s) (hDb s)⟩
  · apply uniformHolderBound_of_support_gap (r := χ.rOut) (R := R) (c := c)
      (M := P * J + M * N) (C := P * C + J * Kχ + (M * D + N * K)) hDb (fun s =>
      (tsupport_fderiv_subset ℝ).trans ((hvs s).trans χ.tsupport_eq.subset)) hrad
    intro s
    have h1 := holderWith_smul_of_norm_le ((hχ.holderOnWith (ball c R)).holderWith)
      (hH s).holderWith (fun x => hp x) (fun x => hd s x x.property)
    have h2 := holderWith_smul_of_norm_le (hK s) ((hD.holderOnWith (ball c R)).holderWith)
      (fun x => hb s x x.property) (fun x => hn x)
    intro x hx y hy
    rw [hder s x hx, hder s y hy]
    exact (holderWith_add h1 h2) (⟨x, hx⟩ : ball c R) ⟨y, hy⟩

end DifferentialGeometry.HarmonicRadius
