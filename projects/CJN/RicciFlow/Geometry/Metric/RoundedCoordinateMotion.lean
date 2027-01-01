/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.Geometry.Metric.QuadraticFiberInvariant

/-! Returning actual approximate coordinate motions to one dense retained set. -/

noncomputable section

namespace RicciFlow.Geometry
open Set WithLp
/-- Actual approximate coordinate motions can be returned to one dense
retained set. The returned points retain tuple translation and the full
transverse quadratic invariant, with explicit rounding costs. -/
theorem exists_rounded_coordinate_motion
    {M : Type*} [MetricSpace M] {k : ℕ} (u : M → EuclideanSpace ℝ (Fin k))
    (Φ : Fin k → ℝ → M → M) (o : M) {G : Set M} {r ρ ε κ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ)
    (hG : G ⊆ Metric.ball o (r / 4))
    (hdense : ∀ y ∈ Metric.ball o (3 * r / 16), ∃ z ∈ G, dist y z ≤ ρ * r)
    (hu : ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r,
      dist (u x) (u y) ≤ 2 * dist x y)
    (hspeed : ∀ j t x, dist (Φ j t x) x ≤ 2 * |t|)
    (hcoord : ∀ j, ∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
      ‖u (Φ j t x) - u x - t • PiLp.single 2 j 1‖ ≤ ε * r)
    (hP : ∀ j, ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
      |dist (Φ j t x) (Φ j s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
        (t - s) * (u x j - u y j) - (t - s) ^ 2 / 2| ≤ κ * r ^ 2) :
    ∃ P : Fin k → ℝ → G → G,
      (∀ j t (x : G), x.val ∈ Metric.ball o (r / 8) → |t| ≤ r / 64 →
        dist (Φ j t x) (P j t x).val ≤ ρ * r ∧
        dist x.val (P j t x).val ≤ 2 * |t| + ρ * r ∧
        ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ (ε + 2 * ρ) * r) ∧
      ∀ j t s (x y : G), x.val ∈ Metric.ball o (r / 8) →
        y.val ∈ Metric.ball o (r / 8) → |t| ≤ r / 64 → |s| ≤ r / 64 →
        |(dist (P j t x).val (P j s y).val ^ 2 -
            ‖u (P j t x).val - u (P j s y).val‖ ^ 2) -
          (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2)| ≤
            (2 * κ + 8 * ε + 20 * ρ) * r ^ 2 := by
  classical
  have hflow j t (x : G) (hx : x.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) :
      Φ j t x ∈ Metric.ball o (3 * r / 16) := by
    have hxo := Metric.mem_ball.mp hx
    have hh := dist_triangle (Φ j t x) x.val o
    exact Metric.mem_ball.mpr (by linarith only [hxo, hh, hspeed j t x, ht, hr])
  have hchoose j t (x : G) : ∃ z : G,
      x.val ∈ Metric.ball o (r / 8) → |t| ≤ r / 64 → dist (Φ j t x) z.val ≤ ρ * r := by
    by_cases hc : x.val ∈ Metric.ball o (r / 8) ∧ |t| ≤ r / 64
    · obtain ⟨z, hz, hnear⟩ := hdense _ (hflow j t x hc.1 hc.2)
      exact ⟨⟨z, hz⟩, fun _ _ => hnear⟩
    · exact ⟨x, fun hx ht => False.elim (hc ⟨hx, ht⟩)⟩
  choose P hnear using hchoose
  have hsmallG (x : G) : x.val ∈ Metric.ball o r :=
    Metric.ball_subset_ball (by linarith) (hG x.property)
  have hsmallF j t (x : G) (hx : x.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) :
      Φ j t x ∈ Metric.ball o r := Metric.ball_subset_ball (by linarith) (hflow j t x hx ht)
  have htuple j t (x : G) (hx : x.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) :
      ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ (ε + 2 * ρ) * r := by
    have hLip := hu (P j t x).val (hsmallG _) (Φ j t x) (hsmallF j t x hx ht)
    rw [dist_eq_norm, dist_comm (P j t x).val] at hLip
    have hv : u (P j t x).val - u x.val - t • PiLp.single 2 j 1 =
        (u (P j t x).val - u (Φ j t x)) + (u (Φ j t x) - u x.val -
          t • PiLp.single 2 j 1) := by abel
    rw [hv]
    have he := hcoord j x x.property t (by linarith)
    exact (norm_add_le _ _).trans (by linarith [hnear j t x hx ht])
  refine ⟨P, ?_, ?_⟩
  · intro j t x hx ht
    refine ⟨hnear j t x hx ht, ?_, htuple j t x hx ht⟩
    have hh := dist_triangle x.val (Φ j t x) (P j t x).val
    rw [dist_comm x.val (Φ j t x)] at hh
    linarith only [hh, hspeed j t x, hnear j t x hx ht]
  · intro j t s x y hx hy ht hs
    let x' := (P j t x).val
    let y' := (P j s y).val
    have hnx := hnear j t x hx ht
    have hny := hnear j s y hy hs
    have hraw := hP j x x.property y y.property t (by linarith) s (by linarith)
    have hround : dist x' y' ≤ r := by
      have h₁ := Metric.mem_ball.mp (hG (P j t x).property)
      have h₂ := Metric.mem_ball.mp (hG (P j s y).property)
      have hh := dist_triangle x' o y'
      rw [dist_comm o y'] at hh
      dsimp only [x', y'] at hh ⊢
      linarith only [hh, h₁, h₂, hr]
    have hactual : dist (Φ j t x) (Φ j s y) ≤ r := by
      have h₁ := Metric.mem_ball.mp (hflow j t x hx ht)
      have h₂ := Metric.mem_ball.mp (hflow j s y hy hs)
      have hh := dist_triangle (Φ j t x) o (Φ j s y)
      rw [dist_comm o (Φ j s y)] at hh
      linarith only [hh, h₁, h₂, hr]
    have hd : |dist x' y' - dist (Φ j t x) (Φ j s y)| ≤ 2 * ρ * r := by
      have h₁ := dist_triangle4 x' (Φ j t x) (Φ j s y) y'
      have h₂ := dist_triangle4 (Φ j t x) x' y' (Φ j s y)
      rw [dist_comm x' (Φ j t x)] at h₁
      rw [dist_comm y' (Φ j s y)] at h₂
      apply abs_le.mpr
      constructor <;> linarith only [h₁, h₂, hnx, hny]
    have hsq : |dist x' y' ^ 2 - dist (Φ j t x) (Φ j s y) ^ 2| ≤ 4 * ρ * r ^ 2 := by
      rw [show dist x' y' ^ 2 - dist (Φ j t x) (Φ j s y) ^ 2 =
        (dist x' y' - dist (Φ j t x) (Φ j s y)) *
          (dist x' y' + dist (Φ j t x) (Φ j s y)) by ring,
        abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      calc
        _ ≤ (2 * ρ * r) * (dist x' y' + dist (Φ j t x) (Φ j s y)) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ (2 * ρ * r) * (2 * r) := mul_le_mul_of_nonneg_left
          (by linarith only [hround, hactual]) (by positivity)
        _ = _ := by ring
    have hQ : |dist x' y' ^ 2 / 2 - dist x.val y.val ^ 2 / 2 -
        (t - s) * (u x.val j - u y.val j) - (t - s) ^ 2 / 2| ≤ (κ + 2 * ρ) * r ^ 2 := by
      have hb := abs_le.mp hsq
      have hp := abs_le.mp hraw
      apply abs_le.mpr
      constructor <;> nlinarith only [hb.1, hb.2, hp.1, hp.2]
    have hn : ‖u x' - u y'‖ ≤ 2 * r := by
      have hh := hu x' (hsmallG _) y' (hsmallG _)
      rw [dist_eq_norm] at hh
      linarith only [hh, hround]
    have ho : ‖u x.val - u y.val + (t - s) • PiLp.single 2 j 1‖ ≤ 2 * r := by
      have hLip := hu x.val (hsmallG _) y.val (hsmallG _)
      rw [dist_eq_norm] at hLip
      have hxy := dist_triangle x.val o y.val
      rw [dist_comm o y.val] at hxy
      have hx' := Metric.mem_ball.mp hx
      have hy' := Metric.mem_ball.mp hy
      have hnorm := norm_add_le (u x.val - u y.val) ((t - s) • PiLp.single 2 j 1)
      simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hnorm
      have hts := abs_sub t s
      linarith only [hLip, hxy, hx', hy', hnorm, hts, ht, hs, hr]
    have hh := abs_quadratic_fiber_defect_change_le u j x.val y.val x' y'
      (htuple j t x hx ht) (htuple j s y hy hs) hn ho hQ
    convert hh using 1
    ring
end RicciFlow.Geometry
