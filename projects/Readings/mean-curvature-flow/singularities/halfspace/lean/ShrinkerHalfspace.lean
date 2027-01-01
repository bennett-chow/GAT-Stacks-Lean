/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A halfspace in the Gaussian metric

A finite measure, positivity on open sets, and continuous densities model the
analytic part of the two-piece argument on an open component. The zero-energy
limit below needs no control of the limiting density at the missing boundary.
The geometric variation identities and minimal-boundary regularity are external.
-/

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two product rules in the ground-state transform, pointwise. -/
-- BEGIN READER halfspace_ground_state
theorem halfspace_ground_state (u f : ℝ) (p v : V) :
    ‖f • p + u • v‖ ^ 2 - ⟪p, (f ^ 2) • p + (2 * u * f) • v⟫
      = u ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring
-- END READER halfspace_ground_state

/-- A derivative supported in a transition of scale s costs at most four. -/
-- BEGIN READER halfspace_strip
theorem halfspace_strip {h s : ℝ} (hs : 0 < s) (hh : 0 ≤ h) (p : V)
    (ha : p = 0 ∨ (h ≤ 2 * s ∧ ‖p‖ ≤ 2 / s)) : ‖h • p‖ ≤ 4 := by
  rcases ha with rfl | ⟨h1, h2⟩
  · simp
  rw [norm_smul, Real.norm_of_nonneg hh]
  calc
    _ ≤ (2 * s) * (2 / s) := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
    _ = 4 := by field_simp; ring
-- END READER halfspace_strip

/-- Combine the two gradient terms for a product of cutoff functions. -/
-- BEGIN READER halfspace_cutoff
theorem halfspace_cutoff {h r t : ℝ} (p q : V)
    (hr : |r| ≤ 1) (ht : |t| ≤ 1) (hp : ‖h • p‖ ≤ 4) (hq : ‖h • q‖ ≤ 4) :
    ‖h • (t • p + r • q)‖ ^ 2 ≤ 64 := by
  rw [smul_add, smul_comm h t, smul_comm h r]
  have hb := norm_add_le (t • h • p) (r • h • q)
  simp only [norm_smul t, norm_smul r, Real.norm_eq_abs] at hb
  have hk : ‖t • h • p + r • h • q‖ ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (h • p)),
      mul_le_mul_of_nonneg_right hr (norm_nonneg (h • q))]
  nlinarith [norm_nonneg (t • h • p + r • h • q)]
-- END READER halfspace_cutoff

/-- A determinant in a principal frame for a Euclidean normal graph. -/
-- BEGIN READER halfspace_area
theorem halfspace_area (a b p q : ℝ) :
    (a ^ 2 + p ^ 2) * (b ^ 2 + q ^ 2) - (p * q) ^ 2 =
      (a * b) ^ 2 + (p * b) ^ 2 + (q * a) ^ 2 := by
  ring
-- END READER halfspace_area

/-- Second derivative of Gaussian area when the first derivatives cancel. -/
-- BEGIN READER halfspace_variation
theorem halfspace_variation (k l f s : ℝ) :
    2 * k * l * f ^ 2 + s - 2 * ((k + l) * f) ^ 2
      + (((k + l) * f) ^ 2 - f ^ 2 / 2) =
      s - (k ^ 2 + l ^ 2 + 1 / 2) * f ^ 2 := by
  ring
-- END READER halfspace_variation

/-- Clipping a competitor against a locally minimizing wall by a union. -/
-- BEGIN READER halfspace_union
theorem halfspace_union {Y : Type*} (P : Set Y → ℝ) (E F A : Set Y)
    (hl : P (F ∪ A) + P (F ∩ A) ≤ P F + P A)
    (ha : P A ≤ P (F ∩ A)) (he : P E ≤ P (F ∪ A)) : P E ≤ P F := by
  linarith
-- END READER halfspace_union

/-- Clipping against the second wall now requires an intersection. -/
-- BEGIN READER halfspace_inter
theorem halfspace_inter {Y : Type*} (P : Set Y → ℝ) (E F A : Set Y)
    (hl : P (F ∪ A) + P (F ∩ A) ≤ P F + P A)
    (ha : P A ≤ P (F ∪ A)) (he : P E ≤ P (F ∩ A)) : P E ≤ P F := by
  linarith
-- END READER halfspace_inter

/-- General signed calibration test. The flux against the reference set
saturates its perimeter, and changing membership cannot decrease the flux. -/
-- BEGIN READER halfspace_wall
theorem halfspace_wall {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (A F : Set Y)
    (z : Y → ℝ) (a b : ℝ)
    (hin : ∀ x ∈ A, z x ≤ 0) (hout : ∀ x ∉ A, 0 ≤ z x)
    (_hi : Integrable (fun x => F.indicator z x - A.indicator z x) μ)
    (hf : (∫ x, (F.indicator z x - A.indicator z x) ∂μ) ≤ b - a) :
    a ≤ b := by
  apply sub_nonneg.mp
  refine le_trans (integral_nonneg ?_) hf
  intro x
  change 0 ≤ F.indicator z x - A.indicator z x
  by_cases ha : x ∈ A <;> by_cases h : x ∈ F
  · simp [ha, h]
  · simpa [ha, h] using hin x ha
  · simpa [ha, h] using hout x ha
  · simp [ha, h]
-- END READER halfspace_wall


/-- The three-dimensional frequency after lifting the height equation.
The surface and volume variation estimates include a bounded weight error. -/
-- BEGIN READER halfspace_frequency
theorem halfspace_frequency {D H : ℝ → ℝ} {r d h C V : ℝ}
    (hr : 0 < r) (hh : 0 < H r) (hd : 0 ≤ D r)
    (hD : HasDerivAt D d r) (hH : HasDerivAt H h r)
    (harea : h ≤ 2 * H r / r + 2 * D r + C * H r)
    (hvolume : D r / r + 2 * V - C * D r ≤ d)
    (hcs : D r ^ 2 ≤ H r * V) :
    -(2 * C) * (r * D r / H r) ≤ deriv (fun t => t * D t / H t) r := by
  have hn := ((hasDerivAt_id' r).fun_mul hD).fun_div hH hh.ne'
  rw [hn.deriv]
  have he := mul_le_mul_of_nonneg_left harea (mul_nonneg hr.le hd)
  have hv := mul_le_mul_of_nonneg_right hvolume hr.le
  have hs := mul_le_mul_of_nonneg_left hcs hr.le
  field_simp at he hv ⊢
  linarith only [he, mul_le_mul_of_nonneg_right hv hh.le, hs]
-- END READER halfspace_frequency

/-- Lifting a height eigenfunction by an exponential removes its potential. -/
-- BEGIN READER halfspace_lift
theorem halfspace_lift (u w b : ℝ) (hb : b ^ 2 = 1 / 2) :
    w * (-u / 2) + b ^ 2 * w * u = 0 := by
  rw [hb]
  ring
-- END READER halfspace_lift


variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]

/-- A uniform bound suffices on a finite-volume component. -/
-- BEGIN READER halfspace_energy_limit
theorem halfspace_energy_limit (e : ℕ → Y → ℝ) (C : ℝ) (hc : ∀ n, Continuous (e n))
    (hb : ∀ n x, ‖e n x‖ ≤ C) (hz : ∀ x, ∀ᶠ n in atTop, e n x = 0) :
    Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := e)
    (f := fun _ => (0 : ℝ)) (fun _ => C)
    (fun n => (hc n).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all μ (hb n))
    (ae_of_all μ fun x => tendsto_const_nhds.congr' ((hz x).mono fun _ hn => hn.symm))
  simpa using h
-- END READER halfspace_energy_limit

/-- Even if the limiting density is unbounded, truncate it before passing to the limit. -/
-- BEGIN READER halfspace_rigidity
theorem halfspace_rigidity [Measure.IsOpenPosMeasure μ]
    (q : Y → ℝ) (d e : ℕ → Y → ℝ)
    (hq : Continuous q) (pq : ∀ x, 0 ≤ q x)
    (hd : ∀ n, Continuous (d n)) (pd : ∀ n x, 0 ≤ d n x)
    (id : ∀ n, Integrable (d n) μ)
    (hi : ∀ x, ∀ᶠ n in atTop, d n x = q x)
    (he : Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0))
    (hle : ∀ n, (∫ x, d n x ∂μ) ≤ ∫ x, e n x ∂μ) :
    ∀ x, q x = 0 := by
  have b : ∀ t : ℝ, 0 ≤ t → ‖min t 1‖ ≤ 1 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht zero_le_one)]
    exact min_le_right _ _
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => min (d n x) 1) (f := fun x => min (q x) 1)
    (fun _ => (1 : ℝ)) (fun n => ((hd n).min continuous_const).aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all μ fun x => b _ (pd n x))
    (ae_of_all μ fun x => tendsto_const_nhds.congr'
      ((hi x).mono fun _ hn => congrArg (fun t => min t 1) hn.symm))
  have hz := le_of_tendsto_of_tendsto' h he fun n =>
    (integral_mono (Integrable.of_bound
        ((hd n).min continuous_const).aestronglyMeasurable 1
        (ae_of_all μ fun x => b _ (pd n x))) (id n)
      (fun x => min_le_left (d n x) 1)).trans (hle n)
  intro x
  by_contra hne
  have hp := lt_of_le_of_ne (pq x) (Ne.symm hne)
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := μ)
    (f := fun x => min (q x) 1) (x := x) (hq.min continuous_const)
    (Integrable.of_bound (hq.min continuous_const).aestronglyMeasurable 1
      (ae_of_all μ fun y => b _ (pq y))) (fun y => le_min (pq y) zero_le_one)
    (ne_of_gt (lt_min hp zero_lt_one))
  exact hz.not_gt hpos
-- END READER halfspace_rigidity

end RicciFlow.MeanCurvature
