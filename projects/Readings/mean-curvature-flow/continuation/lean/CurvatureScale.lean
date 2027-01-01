/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a curvature bound to a disk of controlled slope

Estimates along a single path, at one label, or in fixed coordinates.
The statements do not define an evolving manifold or assert a PDE estimate.
-/

open Set Filter Topology

namespace RicciFlow.MeanCurvature

variable {E : Type*} [NormedAddCommGroup E]

/-- Each diagonal acceleration has norm at most one at unit curvature scale. -/
-- BEGIN READER chart_speed
theorem chart_speed {m : ℕ} (a : Fin m → E) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ i, a i‖ ≤ (m : ℝ) := by
  calc ‖∑ i, a i‖ ≤ ∑ i, ‖a i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ha i
       _ = (m : ℝ) := by simp
-- END READER chart_speed

/-- A bound on speed controls displacement of one label, including at the last time. -/
-- BEGIN READER chart_displacement
theorem chart_displacement [NormedSpace ℝ E] {a b m : ℝ} {f v : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t)
    (hv : ∀ t ∈ Ico a b, ‖v t‖ ≤ m) :
    ‖f b - f a‖ ≤ m * (b - a) := by
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hf hd hv b ⟨hab, le_rfl⟩
-- END READER chart_displacement

/-- Apply to the squared length of one fixed tangent vector in either time direction. -/
-- BEGIN READER chart_metric
theorem chart_metric {a b m : ℝ} {g d : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt g (d t) (Ici t) t)
    (hv : ∀ t ∈ Ico a b, ‖d t‖ ≤ 2 * m * ‖g t‖) :
    ‖g b‖ ≤ ‖g a‖ * Real.exp (2 * m * (b - a)) := by
  rw [← gronwallBound_ε0]
  exact norm_le_gronwallBound_of_norm_deriv_right_le hg hd le_rfl
    (fun t ht ↦ by simpa using hv t ht) b ⟨hab, le_rfl⟩
-- END READER chart_metric

/-- Integrate a linear bound for a right derivative up to the endpoint. -/
-- BEGIN READER chart_quadratic
theorem chart_quadratic [NormedSpace ℝ E] {h C : ℝ} {f v : ℝ → E} (hh : 0 ≤ h)
    (hf : ContinuousOn f (Icc 0 h)) (hz : f 0 = 0)
    (hd : ∀ t ∈ Ico 0 h, HasDerivWithinAt f (v t) (Ici t) t)
    (hv : ∀ t ∈ Ico 0 h, ‖v t‖ ≤ C * t) :
    ‖f h‖ ≤ C * h ^ 2 / 2 := by
  have d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ C * t ^ 2 / 2) (C * x) x := by
    intro x
    convert (((hasDerivAt_id' x).pow 2).const_mul C).div_const 2 using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hf hd
    (by simp [hz]) d hv (x := h) ⟨hh, le_rfl⟩
-- END READER chart_quadratic

/-- The terms are the Taylor error, endpoint displacement, later normal chord
and displacement at the starting point, all in the later normal space. -/
-- BEGIN READER chart_chord
theorem chart_chord [NormedSpace ℝ E] (u e p c q : E) {h d : ℝ} (hh : 0 ≤ h)
    (he : ‖e‖ ≤ h ^ 2 / 2) (hp : ‖p‖ ≤ d)
    (hc : ‖c‖ ≤ (2 * h) ^ 2 / 2) (hq : ‖q‖ ≤ d)
    (H : h • u = e + p + c + q) :
    h * ‖u‖ ≤ 5 / 2 * h ^ 2 + 2 * d := by
  have aux : h * ‖u‖ = ‖h • u‖ := by rw [norm_smul, Real.norm_of_nonneg hh]
  rw [aux, H]
  linarith [norm_add_le e p, norm_add_le (e+p) c, norm_add_le (e+p+c) q]
-- END READER chart_chord

/-- Choosing chord length equal to the square root of the displacement budget. -/
-- BEGIN READER chart_balance
theorem chart_balance {h d s : ℝ} (hh : 0 < h) (hd : d = h ^ 2)
    (ht : h * s ≤ 5 / 2 * h ^ 2 + 2 * d) :
    s ≤ 9 / 2 * h := by
  apply le_of_mul_le_mul_left _ hh
  linarith
-- END READER chart_balance

/-- A transported tangent can pick up at most a further length of normal component. -/
-- BEGIN READER chart_transport
theorem chart_transport (u v : E) {L : ℝ}
    (hu : ‖u‖ ≤ 1 / 8) (hL : L ≤ 1 / 8) (hv : ‖v - u‖ ≤ L) :
    ‖v‖ ≤ 1 / 4 := by
  linarith [norm_le_norm_sub_add v u]
-- END READER chart_transport

/-- Estimate the inverse of projection and the slope from tangent tilt. -/
-- BEGIN READER chart_slope
theorem chart_slope {a b w : ℝ} (hw : 0 ≤ w) (hs : w ≤ a + b) (ht : b ≤ w / 4) :
    w ≤ 2 * a ∧ b ≤ a := by
  constructor <;> linarith
-- END READER chart_slope

/-- The lift cannot consume the available length before reaching the target disk. -/
-- BEGIN READER chart_disk
theorem chart_disk (p z : E) (hp : ‖p‖ ≤ 1 / 4096) (hz : ‖z‖ ≤ 1 / 64)
    {L : ℝ} (hl : L ≤ 2 * ‖z - p‖) : L < 1 / 8 := by
  linarith [norm_sub_le z p]
-- END READER chart_disk

/-- A vertical vector is recovered from a normal vector by subtracting
its horizontal component times the slope. -/
-- BEGIN READER chart_vertical
theorem chart_vertical (w corr : E) {P : ℝ}
    (hw : ‖w‖ ≤ P) (hc : ‖corr‖ ≤ P) : ‖w - corr‖ ≤ 2 * P := by
  linarith [norm_sub_le w corr]
-- END READER chart_vertical

/-- Compare slopes by two Taylor errors and the motion of two endpoints. -/
-- BEGIN READER chart_secants
theorem chart_secants [NormedSpace ℝ E] (v w a b c d : E) {h D : ℝ} (hh : 0 ≤ h)
    (ha : ‖a‖ ≤ 2 * h ^ 2) (hb : ‖b‖ ≤ 2 * h ^ 2)
    (hc : ‖c‖ ≤ 2 * D) (hd : ‖d‖ ≤ 2 * D)
    (H : h • (v - w) = a - b + (c - d)) :
    h * ‖v - w‖ ≤ 4 * h ^ 2 + 4 * D := by
  have aux : h * ‖v - w‖ = ‖h • (v - w)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh]
  rw [aux, H]
  linarith [norm_sub_le a b, norm_sub_le c d, norm_add_le (a-b) (c-d)]
-- END READER chart_secants

/-- Use short secants for small time differences and the a priori slope otherwise. -/
-- BEGIN READER chart_holder
theorem chart_holder {h r s : ℝ} (hh : 0 < h) (hr : 0 < r) (hs : s ≤ 2)
    (small : h ≤ r → h * s ≤ 4 * h ^ 2 + 4 * h ^ 2) :
    s ≤ max 8 (2 / r) * h := by
  by_cases h₁ : h ≤ r
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left 8 (2 / r)) hh.le)
    apply le_of_mul_le_mul_left _ hh
    linarith [small h₁]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 8 (2 / r)) hh.le)
    calc s ≤ 2 := hs
         _ = 2 / r * r := (div_mul_cancel₀ _ hr.ne').symm
         _ ≤ 2 / r * h := mul_le_mul_of_nonneg_left (le_of_not_ge h₁)
           (div_nonneg (by linarith) hr.le)
-- END READER chart_holder

/-- Localizing a linear equation, after supplying the product derivatives.
The mixed term is already contracted with the symmetric coefficient. -/
-- BEGIN READER chart_cutoff
theorem chart_cutoff (u z t s L M P f : ℝ) (eq : t - L = f) :
    (s * u + z * t) - (M * u + 2 * P + z * L) =
      z * f + (s - M) * u - 2 * P := by
  rw [← eq]
  ring
-- END READER chart_cutoff

/-- The top coordinate derivative of the immersion has at most linear growth. -/
-- BEGIN READER chart_growth
theorem chart_growth [NormedSpace ℝ E] {a b K : ℝ} {f v : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t)
    (hv : ∀ t ∈ Ico a b, ‖v t‖ ≤ K * (1 + ‖f t‖)) :
    ‖f b‖ ≤ gronwallBound ‖f a‖ K K (b - a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le hf hd le_rfl _ b ⟨hab, le_rfl⟩
  intro t ht
  linarith [hv t ht]
-- END READER chart_growth

/-- A uniform speed bound leaves a Cauchy sequence along increasing times.
The target may itself be a space of continuous functions. -/
-- BEGIN READER chart_cauchy
theorem chart_cauchy {t : ℕ → ℝ} {T C : ℝ} {u : ℕ → E}
    (hc : 0 ≤ C) (hT : ∀ n, t n ≤ T) (ht : Tendsto t atTop (𝓝 T))
    (hu : ∀ i j, i ≤ j → dist (u i) (u j) ≤ C * (t j - t i)) :
    CauchySeq u := by
  apply cauchySeq_of_le_tendsto_0' (fun i ↦ C * (T - t i))
  · intro i j hij
    exact (hu i j hij).trans (mul_le_mul_of_nonneg_left (by linarith [hT j]) hc)
  · simpa using ((tendsto_const_nhds (x := T)).sub ht).const_mul C
-- END READER chart_cauchy

/-- A fixed lower dilation bound passes to the limit, so the limiting
differential still separates distinct vectors. -/
-- BEGIN READER chart_limit
theorem chart_limit {V : Type*} [MetricSpace V] (A : ℕ → V → E) (L : V → E)
    {c : ℝ} (hc : 0 < c)
    (ha : ∀ n x y, c * dist x y ≤ dist (A n x) (A n y))
    (hl : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x))) :
    Function.Injective L := by
  intro x y h
  have le : c * dist x y ≤ dist (L x) (L y) :=
    ge_of_tendsto ((hl x).dist (hl y)) (Eventually.of_forall fun n ↦ ha n x y)
  rw [h, dist_self] at le
  by_contra hxy
  exact (mul_pos hc (dist_pos.mpr hxy)).not_ge le
-- END READER chart_limit

end RicciFlow.MeanCurvature
