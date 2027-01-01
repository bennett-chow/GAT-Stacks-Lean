/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.DoubleBallGeometry
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDensity

/-! # Extending a scalar product map from a closed interior core to the open ball -/

noncomputable section

open Set Metric WithLp

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Contract an open ball radially onto its closed smaller core. No
continuity or uniqueness of minimizing geodesics is required. -/
theorem exists_radial_core_retraction (p : X) {P R : ℝ} (hP : 0 ≤ P)
    (hgeo : ∀ x : X, ∃ γ : Path p x, IsUnitSpeedParametrizedSegment γ) :
    ∃ ρ : ball p R → closedBall p P, (∀ x, x.val ∈ closedBall p P → (ρ x).val = x.val) ∧
      ∀ x, dist x.val (ρ x).val ≤ max (R - P) 0 := by
  classical
  suffices H : ∀ x : ball p R, ∃ y : closedBall p P, (x.val ∈ closedBall p P → y.val = x.val) ∧
      dist x.val y.val ≤ max (R - P) 0 by
    choose ρ hρ hd using H
    exact ⟨ρ,hρ,hd⟩
  intro x
  by_cases hx : x.val ∈ closedBall p P
  · exact ⟨⟨x.val,hx⟩, fun _ => rfl, by simp⟩
  have hPx : P < dist p x.val := by simpa only [mem_closedBall, not_le, dist_comm p] using hx
  have hpos := hP.trans_lt hPx
  let t : unitInterval := ⟨P / dist p x.val, div_nonneg hP hpos.le, (div_le_one hpos).mpr hPx.le⟩
  obtain ⟨γ,hγ⟩ := hgeo x.val
  have h0 := hγ t 0
  have h1 := hγ 1 t
  rw [Path.source] at h0
  rw [Path.target] at h1
  change dist (γ t) p = |P / dist p x.val - 0| * dist p x.val at h0
  rw [sub_zero, abs_of_nonneg (div_nonneg hP hpos.le), div_mul_cancel₀ _ hpos.ne'] at h0
  change dist x.val (γ t) = |1 - P / dist p x.val| * dist p x.val at h1
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2), sub_mul, one_mul,
    div_mul_cancel₀ _ hpos.ne'] at h1
  refine ⟨⟨γ t,h0.le⟩,fun h => (hx h).elim, ?_⟩
  rw [h1, dist_comm p]
  exact (sub_le_sub_right x.property.le P).trans (le_max_left ..)

private theorem product_dist_le_sum {Y : Type*} [PseudoMetricSpace Y] (x y : WithLp 2 (ℝ × Y)) :
    dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [prod_dist_sq_eq_of_L2]
  nlinarith [mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (dist_nonneg (x := x.snd) (y := y.snd))]

/-- A scalar map on an inner core extends to the open ball, keeps its exact
first component, and fixes the actual level. Travel and coordinate bounds
on the radial retraction control all distortion introduced by the extension. -/
theorem exists_scalar_extension_to_ball (p : X) (v : X → ℝ) {T : Set X} {P R κ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hm : ∀ x ∈ ball p R, v x = 0 → x ∈ T)
    (π : closedBall p P → T) (hfix : ∀ x, v x.val = 0 → (π x).val = x.val)
    (hcal : ∀ x, dist x.val (π x).val ≤ |v x.val| + η)
    (hd : ∀ x y, |dist (toLp 2 (v x.val, π x)) (toLp 2 (v y.val, π y)) - dist x.val y.val| ≤ η)
    (ρ : ball p R → closedBall p P) (hρ : ∀ x, x.val ∈ closedBall p P → (ρ x).val = x.val)
    (hρd : ∀ x, dist x.val (ρ x).val ≤ κ) (hρv : ∀ x, |v x.val - v (ρ x).val| ≤ 2 * κ) :
    ∃ ψ : ball p R → T, (∀ x, v x.val = 0 → (ψ x).val = x.val) ∧
      (∀ (x : ball p R) (hx : x.val ∈ closedBall p P), ψ x = π ⟨x.val,hx⟩) ∧
      ∀ x y, |dist (toLp 2 (v x.val, ψ x)) (toLp 2 (v y.val, ψ y)) - dist x.val y.val| ≤
        12 * κ + 3 * η := by
  classical
  let ψ (x : ball p R) : T := if h : v x.val = 0 then ⟨x.val,hm x.val x.property h⟩ else π (ρ x)
  have hval (x : ball p R) (h : v x.val = 0) : (ψ x).val = x.val := by simp [ψ,h]
  have hcore (x : ball p R) (hx : x.val ∈ closedBall p P) : ψ x = π ⟨x.val,hx⟩ := by
    by_cases h : v x.val = 0
    · exact Subtype.ext ((hval x h).trans (hfix ⟨x.val,hx⟩ h).symm)
    · simpa [ψ,h] using congrArg π (show ρ x = ⟨x.val,hx⟩ from Subtype.ext (hρ x hx))
  refine ⟨ψ,hval,hcore,?_⟩
  let F (x : ball p R) := toLp 2 (v x.val, ψ x)
  let G (x : closedBall p P) := toLp 2 (v x.val, π x)
  have hE (x : ball p R) : dist (F x) (G (ρ x)) ≤ 5 * κ + η := by
    have htr : dist (ψ x) (π (ρ x)) ≤ 3 * κ + η := by
      by_cases h : v x.val = 0
      · change dist (ψ x).val (π (ρ x)).val ≤ _
        rw [hval x h]
        have hh := hρv x
        rw [h, zero_sub, abs_neg] at hh
        linarith [dist_triangle x.val (ρ x).val (π (ρ x)).val, hρd x, hcal (ρ x)]
      · simp only [ψ, dite_eq_right h, dist_self]
        positivity
    have hh := product_dist_le_sum (F x) (G (ρ x))
    change dist _ _ ≤ dist (v x.val) (v (ρ x).val) + dist (ψ x) (π (ρ x)) at hh
    rw [Real.dist_eq] at hh
    linarith [hρv x]
  intro x y
  change |dist (F x) (F y) - dist x.val y.val| ≤ _
  have hD := abs_le.mp (hd (ρ x) (ρ y))
  change -η ≤ dist (G (ρ x)) (G (ρ y)) - dist (ρ x).val (ρ y).val ∧
    dist (G (ρ x)) (G (ρ y)) - dist (ρ x).val (ρ y).val ≤ η at hD
  have h1 := dist_triangle4 (F x) (G (ρ x)) (G (ρ y)) (F y)
  have h2 := dist_triangle4 (G (ρ x)) (F x) (F y) (G (ρ y))
  have h3 := dist_triangle4 x.val (ρ x).val (ρ y).val y.val
  have h4 := dist_triangle4 (ρ x).val x.val y.val (ρ y).val
  rw [dist_comm (G (ρ y)) (F y)] at h1
  rw [dist_comm (G (ρ x)) (F x)] at h2
  rw [dist_comm (ρ y).val y.val] at h3
  rw [dist_comm (ρ x).val x.val] at h4
  exact abs_le.mpr ⟨by linarith [hE x, hE y, hρd x, hρd y, hD.1],
    by linarith [hE x, hE y, hρd x, hρd y, hD.2]⟩

end Metric
