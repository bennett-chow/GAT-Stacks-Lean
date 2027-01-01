/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ChartZero

/-! # Exact fiber lifting in a metric chart under coordinate-preserving approximations -/

noncomputable section

open Set Metric WithLp
open scoped NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The metric data needed from a chart at a source point. Ambient distances
appear in both inequalities, and the chart covers a genuine ambient ball. -/
def AdmitsEuclideanMetricChart {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (x : X) (a A ρ : ℝ) (C : ℝ≥0) : Prop :=
  ∃ φ : Euc n → X, φ 0 = x ∧ LipschitzOnWith C φ (ball 0 A) ∧
    (∀ v ∈ closedBall (0 : Euc n) a, ∀ w ∈ closedBall (0 : Euc n) a,
      dist v w ≤ C * dist (φ v) (φ w)) ∧ ball x ρ ⊆ φ '' closedBall 0 a

/-- Under a small-distortion metric approximation carrying the continuous
source coordinates to the first product factor, every nearby transverse
value is approximated by an exact source zero. The chart is only assumed
at the center, and the density hypothesis is local in the target. -/
theorem AdmitsEuclideanMetricChart.exists_zero_near_transverse {n k : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : X} {a A ρ r δ : ℝ} {C : ℝ≥0}
    (hchart : AdmitsEuclideanMetricChart n c a A ρ C) (hA : 0 < A) (hr : 0 < r) (hδ : 0 ≤ δ)
    (F : X → WithLp 2 (Euc k × Y)) (u : X → Euc k) (s : Y) (U : Set X)
    (hc : c ∈ U) (hU : ball c (C * A + 1) ⊆ U)
    (hd : ∀ x ∈ U, ∀ y ∈ U, |dist (F x) (F y) - dist x y| ≤ δ)
    (hden : ∀ y ∈ ball (F c) (ρ - 2 * δ), ∃ x ∈ U, dist (F x) y ≤ δ)
    (hu : ContinuousOn u (ball c (C * A + 1))) (hl : ∀ x ∈ U, dist (u x) (F x).fst ≤ δ)
    (hnear : dist (toLp 2 (0, s)) (F c) + r + 2 * δ < ρ)
    (hroom : a + Real.sqrt n * (3 * C * δ) < A)
    (hacc : C * (Real.sqrt n * (3 * C * δ)) + 3 * δ ≤ r) :
    ∃ x ∈ U, u x = 0 ∧ dist (F x) (toLp 2 (0, s)) ≤ C * (Real.sqrt n * (3 * C * δ)) + 3 * δ := by
  obtain ⟨φ, hφ0, hφ, hlow, hcover⟩ := hchart
  have zeroA : (0 : Euc n) ∈ ball 0 A := mem_ball_self hA
  have haA : a < A := by
    have ht : 0 ≤ Real.sqrt n * (3 * (C : ℝ) * δ) := by positivity
    linarith
  have hφB : MapsTo φ (ball 0 A) (ball c (C * A + 1)) := by
    intro v hv
    have h := hφ.dist_le_mul v hv 0 zeroA
    rw [hφ0] at h
    have hm := mul_le_mul_of_nonneg_left (mem_ball.mp hv).le C.coe_nonneg
    exact lt_of_le_of_lt h (by linarith)
  have hφU : MapsTo φ (ball 0 A) U := fun _ hv => hU (hφB hv)
  have haU (v : Euc n) (hv : v ∈ closedBall 0 a) : φ v ∈ U :=
    hφU ((mem_closedBall.mp hv).trans_lt haA)
  obtain ⟨v, hv, hzero, hclose⟩ := DifferentialGeometry.exists_chart_zero_near_product_fiber
    (F ∘ φ) (u ∘ φ) s hr hδ C (by
      intro x hx y hy
      apply (hlow x hx y hy).trans
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      change dist (φ x) (φ y) ≤ dist (F (φ x)) (F (φ y)) + δ
      linarith [(abs_le.mp (hd _ (haU x hx) _ (haU y hy))).1]) (by
      intro x hx y hy
      have h := (abs_le.mp (hd _ (hφU hx) _ (hφU hy))).2
      change dist (F (φ x)) (F (φ y)) ≤ (C : ℝ) * dist x y + δ
      linarith [hφ.dist_le_mul x hx y hy])
    (hu.comp hφ.continuousOn hφB) (fun x hx => hl (φ x) (hφU hx)) (by
      intro z
      let γ := toLp 2 (r • z.val, s)
      have hγ : dist γ (toLp 2 (0, s)) ≤ r := by
        rw [show dist γ (toLp 2 (0, s)) = dist (r • z.val) 0 from dist_toLp_same_transverse ..,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
        exact (mul_le_mul_of_nonneg_left hz hr.le).trans_eq (mul_one r)
      have hγc := dist_triangle γ (toLp 2 (0, s)) (F c)
      obtain ⟨x, hxU, hxy⟩ := hden γ (show dist γ (F c) < ρ - 2 * δ by linarith)
      have hxc : x ∈ ball c ρ := by
        have hh := (abs_le.mp (hd x hxU c hc)).1
        have ht := dist_triangle (F x) γ (F c)
        change dist x c < ρ
        linarith
      obtain ⟨w, hw, hφw⟩ := hcover hxc
      exact ⟨w, hw, by simpa only [Function.comp_apply, hφw] using hxy⟩)
    hroom hacc
  exact ⟨φ v, hφU hv, hzero, hclose⟩

end Metric
