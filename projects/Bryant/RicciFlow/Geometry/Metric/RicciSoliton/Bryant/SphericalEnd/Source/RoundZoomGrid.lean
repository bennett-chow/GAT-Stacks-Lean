/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomBalls

/-! # Realizing all Euclidean distances in the magnified source slices -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry Real
open scoped Topology
namespace BryantBlueprint.SphericalEnd

private theorem roundZoom_dist_of_coords (s : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ)
    (hk : ∀ n, 0 < k n) (hr : Tendsto (fun n => k n * sliceRadius (s n)) atTop atTop)
    (o x y : ℕ → RoundCylinder) {D d : ℝ} (hD : 0 ≤ D)
    (hx : ∀ᶠ n in atTop, k n * roundCylinderLength (s n) (o n) (x n) ≤ D)
    (hy : ∀ᶠ n in atTop, k n * roundCylinderLength (s n) (o n) (y n) ≤ D)
    (hd : Tendsto (fun n => dist (roundZoomMap (s n) (k n) (o n) (x n))
      (roundZoomMap (s n) (k n) (o n) (y n))) atTop (𝓝 d)) :
    Tendsto (fun n => k n * roundCylinderLength (s n) (x n) (y n)) atTop (𝓝 d) := by
  let δ (n : ℕ) := D/(k n * sliceRadius (s n))
  have hδ : Tendsto δ atTop (𝓝 0) := hr.const_div_atTop D
  have he := hx.and (hy.and ((hr.eventually_ge_atTop D).and
    (hδ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))))
  have hpos (n : ℕ) : 0 ≤ δ n := div_nonneg hD (mul_pos (hk n) (sliceRadius_pos _)).le
  have h₁ := hd.div ((tendsto_const_nhds (x := (1 : ℝ))).add hδ) (by norm_num)
  have h₂ := hd.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).pow 2) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h₁) (by simpa using h₂)
  · filter_upwards [he] with n h
    have hb := (roundZoomMap_ball_bounds _ (hk n) hD h.2.2.1 _ _ _ h.1 h.2.1).2
    exact (div_le_iff₀ (by linarith [hpos n] : 0 < 1+δ n)).mpr (by simpa only [mul_comm] using hb)
  · filter_upwards [he] with n h
    have hb := (roundZoomMap_ball_bounds _ (hk n) hD h.2.2.1 _ _ _ h.1 h.2.1).1
    exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h.2.2.2))).mpr
      (by simpa only [mul_comm] using hb)

/-- Even for a moving center, every point of Euclidean four-space can be
represented in the full source slices, with convergence of all pair distances
and a uniform displacement estimate for each representative sequence. -/
theorem exists_roundZoom_grid {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (s : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (s n)) atTop atTop)
    (φ : ∀ n, X n → RoundCylinder) (hsur : ∀ n, Function.Surjective (φ n))
    (hφ : ∀ n x y, dist x y = k n * roundCylinderLength (s n) (φ n x) (φ n y))
    (o : ∀ n, X n) :
    ∃ a : ∀ n, Euc 4 → X n, (∀ n, a n 0 = o n) ∧
      (∀ n v, dist (o n) (a n v) ≤ (π+1)*‖v‖) ∧
      ∀ v w, Tendsto (fun n => dist (a n v) (a n w)) atTop (𝓝 (dist v w)) := by
  classical
  have hex (n : ℕ) (v : Euc 4) : ∃ x : X n, (v = 0 → x = o n) ∧
      dist (o n) x ≤ (π+1)*‖v‖ ∧
      (‖v‖ < k n * sliceRadius (s n) → roundZoomMap (s n) (k n) (φ n (o n)) (φ n x) = v) := by
    by_cases hv : v = 0
    · subst v
      exact ⟨o n, fun _ => rfl, by simp, fun _ => roundZoomMap_center ..⟩
    by_cases h : ‖v‖ < k n * sliceRadius (s n)
    · obtain ⟨x, hx, hb⟩ := exists_roundZoomMap_eq_of_norm_lt _ (hk n) (φ n (o n)) v h
      obtain ⟨y, rfl⟩ := hsur n x
      exact ⟨y, fun hv' => (hv hv').elim, (hφ n _ _).symm ▸ hb, fun _ => hx⟩
    · exact ⟨o n, fun _ => rfl, by simpa only [dist_self] using
        (mul_nonneg (by linarith [Real.pi_pos]) (norm_nonneg v)), fun hc => (h hc).elim⟩
  choose a ha using hex
  refine ⟨a, fun n => (ha n 0).1 rfl, fun n v => (ha n v).2.1, ?_⟩
  intro v w
  let D := max ((π+1)*‖v‖) ((π+1)*‖w‖)
  have hav (n) := ((ha n v).2.1).trans (le_max_left _ ((π+1)*‖w‖))
  have haw (n) := ((ha n w).2.1).trans (le_max_right ((π+1)*‖v‖) _)
  simp only [hφ]
  apply roundZoom_dist_of_coords s k hk hr (fun n => φ n (o n)) _ _ (D := D)
      (dist_nonneg.trans (hav 0))
  · exact Eventually.of_forall fun n => hφ n _ _ ▸ hav n
  · exact Eventually.of_forall fun n => hφ n _ _ ▸ haw n
  apply tendsto_const_nhds.congr'
  filter_upwards [hr.eventually_gt_atTop ‖v‖, hr.eventually_gt_atTop ‖w‖] with n hv hw
  rw [(ha n v).2.2 hv,(ha n w).2.2 hw]

end BryantBlueprint.SphericalEnd
