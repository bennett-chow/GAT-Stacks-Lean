/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration of turning on a lifted geodesic edge

In edge coordinates let the horizontal speed be v and the constant positive vertical
speed be p. In a parallel orthonormal frame the tangent angle from the vertical is
arctan (v / p). Curvature is its absolute derivative divided by the lifted speed.
The statements below concern this scalar expression on the rising half of the edge.
In the last result s is the global parameter and l is the circumference.
-/

noncomputable section

namespace RicciFlow.Poincare.RampPeak

open Set

-- BEGIN READER exists_large_turn
/-- The angle traverses π/4 by the time the horizontal speed reaches p.
Some point before the midpoint has large turning per unit arclength. -/
theorem exists_large_turn (v : ℝ → ℝ) (hzero : v 0 = 0)
    (hc : ContinuousOn v (Icc 0 (1 / 2))) (hd : DifferentiableOn ℝ v (Ioo 0 (1 / 2)))
    (hm : MonotoneOn v (Icc 0 (1 / 2))) {p : ℝ} (hp : 0 < p) (hsmall : p < v (1 / 2)) :
    ∃ x ∈ Ioo (0 : ℝ) (1 / 2),
      Real.pi / (2 * Real.sqrt 2 * p) <
        |deriv (fun y => Real.arctan (v y / p)) x| / Real.sqrt (p ^ 2 + v x ^ 2) := by
  obtain ⟨r, hr, hrp⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
    (show p ∈ Icc (v 0) (v (1 / 2)) from ⟨by rw [hzero]; exact hp.le, hsmall.le⟩)
  have hr0 : 0 < r := hr.1.lt_of_ne fun h => by
    rw [← h, hzero] at hrp
    exact hp.ne hrp
  have hhalf : r < 1 / 2 := hr.2.lt_of_ne fun h => by
    rw [h] at hrp
    exact hsmall.ne hrp.symm
  let θ (y : ℝ) := Real.arctan (v y / p)
  have hθ : ContinuousOn θ (Icc 0 r) :=
    Real.continuous_arctan.comp_continuousOn ((hc.mono (Icc_subset_Icc_right hr.2)).div_const p)
  have hθ' : DifferentiableOn ℝ θ (Ioo 0 r) :=
    Real.differentiable_arctan.comp_differentiableOn
      ((hd.mono (Ioo_subset_Ioo_right hr.2)).div_const p)
  obtain ⟨x, hx, hturn⟩ := exists_deriv_eq_slope θ hr0 hθ hθ'
  have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.trans hhalf⟩
  refine ⟨x, hx', ?_⟩
  have hθ0 : θ 0 = 0 := by simp [θ, hzero]
  have hθr : θ r = Real.pi / 4 := by simp [θ, hrp, hp.ne', Real.arctan_one]
  rw [hθ0, hθr, sub_zero, sub_zero] at hturn
  have hlo : 0 ≤ v x := by
    rw [← hzero]
    exact hm ⟨le_rfl, hr.1.trans hr.2⟩ (Ioo_subset_Icc_self hx') hx.1.le
  have hhi : v x ≤ p := by
    rw [← hrp]
    exact hm (Ioo_subset_Icc_self hx') hr hx.2.le
  have hspeed : Real.sqrt (p ^ 2 + v x ^ 2) ≤ Real.sqrt 2 * p := by
    calc
      _ ≤ Real.sqrt (2 * p ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [mul_self_le_mul_self hlo hhi])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hp.le]
  have hangle : Real.pi / 2 < deriv θ x := by
    rw [hturn, lt_div_iff₀ hr0]
    nlinarith [mul_lt_mul_of_pos_left hhalf Real.pi_pos]
  have hpos : 0 < Real.sqrt (p ^ 2 + v x ^ 2) := by positivity
  calc
    _ = (Real.pi / 2) / (Real.sqrt 2 * p) := by rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ (Real.pi / 2) / Real.sqrt (p ^ 2 + v x ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos hspeed
    _ < _ := div_lt_div_of_pos_right (hangle.trans_le (le_abs_self _)) hpos
-- END READER exists_large_turn

-- BEGIN READER unbounded_turn
/-- No fixed ceiling on the pointwise turning rate works for all small vertical
speeds, even with the same positive edge and the same flattening profile. -/
theorem unbounded_turn (v : ℝ → ℝ) (hzero : v 0 = 0)
    (hc : ContinuousOn v (Icc 0 (1 / 2))) (hd : DifferentiableOn ℝ v (Ioo 0 (1 / 2)))
    (hm : MonotoneOn v (Icc 0 (1 / 2))) (hmid : 0 < v (1 / 2)) (B : ℝ) :
    ∃ δ > (0 : ℝ), ∀ p ∈ Ioo (0 : ℝ) δ, ∃ x ∈ Ioo (0 : ℝ) (1 / 2),
      B < |deriv (fun y => Real.arctan (v y / p)) x| / Real.sqrt (p ^ 2 + v x ^ 2) := by
  let M := |B| + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := min (v (1 / 2)) (Real.pi / (2 * Real.sqrt 2 * M))
  have hδ : 0 < δ := lt_min hmid (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  obtain ⟨x, hx, hrate⟩ :=
    exists_large_turn v hzero hc hd hm hp.1 (hp.2.trans_le (min_le_left _ _))
  refine ⟨x, hx, lt_trans ?_ hrate⟩
  have hsmall : p < Real.pi / (2 * Real.sqrt 2 * M) :=
    hp.2.trans_le (min_le_right _ _)
  have hbound : M < Real.pi / (2 * Real.sqrt 2 * p) := by
    have hp0 := hp.1
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hsmall
    convert hsmall using 1
    ring
  exact lt_trans (by unfold M; linarith [le_abs_self B]) hbound
-- END READER unbounded_turn

-- BEGIN READER exists_large_turn_on_piece
/-- Use the original period-one parameter s on edge i. The derivative of the
angle and the speed both acquire the same factor N. The point lies strictly
inside the edge, where the geodesic calculation is valid. -/
theorem exists_large_turn_on_piece (v : ℝ → ℝ) (hzero : v 0 = 0)
    (hc : ContinuousOn v (Icc 0 (1 / 2))) (hd : DifferentiableOn ℝ v (Ioo 0 (1 / 2)))
    (hm : MonotoneOn v (Icc 0 (1 / 2))) (i : ℝ) {N l : ℝ}
    (hN : 0 < N) (hl : 0 < l) (hsmall : l / N < v (1 / 2)) :
    ∃ s ∈ Ioo (i / N) ((i + 1 / 2) / N),
      Real.pi * N / (2 * Real.sqrt 2 * l) <
        |deriv (fun y => Real.arctan (N * v (N * y - i) / l)) s| /
          Real.sqrt (l ^ 2 + (N * v (N * s - i)) ^ 2) := by
  have hp := div_pos hl hN
  obtain ⟨x, hx, hturn⟩ := exists_large_turn v hzero hc hd hm hp hsmall
  let s := (x + i) / N
  have hs : N * s - i = x := by
    unfold s
    rw [mul_div_cancel₀ _ hN.ne', add_sub_cancel_right]
  refine ⟨s, ⟨(div_lt_div_iff_of_pos_right hN).mpr (by linarith [hx.1]),
    (div_lt_div_iff_of_pos_right hN).mpr (by linarith [hx.2])⟩, ?_⟩
  let θ (z : ℝ) := Real.arctan (v z / (l / N))
  have hdv := hd.differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hθ : DifferentiableAt ℝ θ (N * s - i) := by
    rw [hs]
    exact Real.differentiable_arctan.differentiableAt.comp x (hdv.div_const _)
  have hslope : HasDerivAt (fun y => N * y - i) N s := by
    simpa using ((hasDerivAt_id' s).const_mul N).sub_const i
  have hang : deriv (fun y => Real.arctan (N * v (N * y - i) / l)) s =
      deriv θ x * N := by
    have heq : (fun y => Real.arctan (N * v (N * y - i) / l)) =
        θ ∘ (fun y => N * y - i) := by
      ext y
      simp only [Function.comp_apply, θ, div_div_eq_mul_div, mul_comm N (v _)]
    rw [heq, (hθ.hasDerivAt.comp s hslope).deriv]
    simp only [hs]
  have hspeed : Real.sqrt (l ^ 2 + (N * v x) ^ 2) =
      Real.sqrt ((l / N) ^ 2 + v x ^ 2) * N := by
    have heq : l ^ 2 + (N * v x) ^ 2 = ((l / N) ^ 2 + v x ^ 2) * N ^ 2 := by
      rw [add_mul, ← mul_pow, div_mul_cancel₀ _ hN.ne', mul_comm N (v x), mul_pow]
    rw [heq, Real.sqrt_mul' _ (sq_nonneg N), Real.sqrt_sq hN.le]
  rw [hang, abs_mul, abs_of_pos hN, hs, hspeed, mul_div_mul_right _ _ hN.ne',
    show Real.pi * N / (2 * Real.sqrt 2 * l) =
      Real.pi / (2 * Real.sqrt 2 * (l / N)) by rw [← mul_div_assoc, div_div_eq_mul_div]]
  exact hturn
-- END READER exists_large_turn_on_piece

end RicciFlow.Poincare.RampPeak
