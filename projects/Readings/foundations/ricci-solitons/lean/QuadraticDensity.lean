/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quadratic density from signed Gaussian estimates

The geometric estimates supply the one-sided differential inequality, the weight
approximations, and the integrated trace identity. These arguments allow a zero limit.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open Filter Set
open scoped Topology

/-- The two high-curvature terms control the same scalar density throughout the cutoff. -/
-- BEGIN READER scalar_margin
theorem scalar_margin {S ξ B d : ℝ} (hS : 4 ≤ S) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1)
    (hb : B ≤ -d * S) :
    ξ * B + (1 - ξ) * (1 - S) ≤ -min d (3 / 4) * S := by
  have hx : B ≤ -min d (3 / 4) * S := by
    nlinarith [min_le_left d (3 / 4)]
  have hy : 1 - S ≤ -min d (3 / 4) * S := by
    nlinarith [min_le_right d (3 / 4)]
  linarith [mul_le_mul_of_nonneg_left hx h0, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h1)]
-- END READER scalar_margin

/-- Add an explicit vanishing correction to remove an integrable upper error. -/
-- BEGIN READER correct_power
theorem correct_power {Y : ℝ → ℝ} {C η t a : ℝ} (ht : 0 < t) (he : 0 < η)
    (hd : DifferentiableAt ℝ Y t)
    (hb : deriv Y t ≤ C * t ^ (-η - 1) - a / t ^ 2) :
    DifferentiableAt ℝ (fun u : ℝ => Y u + C / η * u ^ (-η)) t ∧
    deriv (fun u : ℝ => Y u + C / η * u ^ (-η)) t ≤ -a / t ^ 2 := by
  have h := hd.hasDerivAt.add
    ((Real.hasDerivAt_rpow_const (x := t) (p := -η) (Or.inl ht.ne')).const_mul (C / η))
  refine ⟨h.differentiableAt, ?_⟩
  change deriv (Y + fun u : ℝ => C / η * u ^ (-η)) t ≤ _
  rw [h.deriv]
  have hc : C / η * (-η * t ^ (-η - 1)) = -(C * t ^ (-η - 1)) := by
    field_simp
  rw [hc, neg_div]
  linarith
-- END READER correct_power

/-- A nonnegative corrected ratio decreases. Freezing the increasing loss at each
starting time bounds its normalized value by the remaining drop of the ratio. -/
-- BEGIN READER decreasing_loss
theorem decreasing_loss {G A : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : ∀ t ≥ T, 0 ≤ G t) (ha : ∀ t ≥ T, 0 ≤ A t)
    (hm : MonotoneOn A (Ici T)) (hd : ∀ t ≥ T, DifferentiableAt ℝ G t)
    (hb : ∀ t ≥ T, deriv G t ≤ -A t / t ^ 2) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto G atTop (𝓝 L) ∧
      (∀ t ≥ T, A t / t ≤ G t - L) ∧ Tendsto (fun t => A t / t) atTop (𝓝 0) := by
  have hmono : AntitoneOn G (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt)
    intro t ht
    have h : T ≤ t := interior_subset ht
    exact (hb t h).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha t h)) (sq_nonneg t))
  let Q := fun t => G (max T t)
  have hq : Antitone Q := fun _ _ hxy =>
    hmono (mem_Ici.mpr (le_max_left T _)) (mem_Ici.mpr (le_max_left T _)) (max_le_max le_rfl hxy)
  have hbd : BddBelow (range Q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hp _ (le_max_left _ _)
  have he : Q =ᶠ[atTop] G := by
    filter_upwards [eventually_ge_atTop T] with t ht
    exact congrArg G (max_eq_right ht)
  let L := ⨅ t, Q t
  have hl : Tendsto G atTop (𝓝 L) := (tendsto_atTop_ciInf hq hbd).congr' he
  have hdrop (t : ℝ) (ht : T ≤ t) : A t / t ≤ G t - L := by
    let F := fun u : ℝ => G u - A t * u⁻¹
    have hf (u : ℝ) (hu : t ≤ u) :
        HasDerivAt F (deriv G u - A t * (-(u ^ 2)⁻¹)) u :=
      (hd u (ht.trans hu)).hasDerivAt.sub
        ((hasDerivAt_inv (hT.trans_le (ht.trans hu)).ne').const_mul (A t))
    have hdec : AntitoneOn F (Ici t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici t)
        (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      intro u hu
      have h : t ≤ u := interior_subset hu
      rw [(hf u h).deriv, mul_neg, ← div_eq_mul_inv, sub_nonpos, ← neg_div]
      exact (hb u (ht.trans h)).trans
        (div_le_div_of_nonneg_right (neg_le_neg (hm ht (ht.trans h) h)) (sq_nonneg u))
    have hfl : Tendsto F atTop (𝓝 L) := by
      simpa only [mul_zero, sub_zero] using
        hl.sub ((tendsto_const_nhds (x := A t)).mul tendsto_inv_atTop_zero)
    have hle : L ≤ F t := le_of_tendsto hfl <| (eventually_ge_atTop t).mono fun _ hu =>
      hdec (mem_Ici.mpr le_rfl) hu hu
    exact le_sub_comm.mp (by simpa only [F, div_eq_mul_inv] using hle : L ≤ G t - A t / t)
  refine ⟨L, ge_of_tendsto hl ((eventually_ge_atTop T).mono hp), hl, hdrop, ?_⟩
  have hh := hl.sub (tendsto_const_nhds (x := L))
  rw [sub_self] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    ((eventually_ge_atTop T).mono fun t ht => div_nonneg (ha t ht) (hT.le.trans ht))
    ((eventually_ge_atTop T).mono hdrop)
-- END READER decreasing_loss

/-- The cutoff and the onset of convergence can both depend on the desired accuracy.
Only the final quantity Q stays fixed. -/
-- BEGIN READER limit_by_approximation
theorem limit_by_approximation {Q : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : ℝ → ℝ) (L : ℝ), Tendsto Y atTop (𝓝 L) ∧
      ∀ᶠ t in atTop, |Q t - Y t| ≤ ε) :
    ∃ l : ℝ, Tendsto Q atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨Y, L, hl, hb⟩ := h (ε / 4) (by positivity)
  obtain ⟨t, ht⟩ := eventually_atTop.1
    (hb.and (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)))
  refine ⟨t, fun u hu v hv => ?_⟩
  have hu' := ht u hu
  have hv' := ht v hv
  rw [Real.dist_eq] at hu' hv' ⊢
  rw [abs_le, abs_lt] at hu' hv'
  rw [abs_lt]
  constructor <;> linarith
-- END READER limit_by_approximation

/-- In dimension four the trace equation recovers Gaussian volume at the quadratic
scale from Gaussian scalar mass. The quartic coefficient has to vanish. -/
-- BEGIN READER trace_limit
theorem trace_limit {Z R : ℝ → ℝ} {L : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt Z ((2 * Z t - (1 - t⁻¹) * R t) / t) t)
    (hz : Tendsto (fun t => Z t / t ^ 2) atTop (𝓝 0))
    (hr : Tendsto (fun t => R t / t) atTop (𝓝 L)) :
    Tendsto (fun t => Z t / t) atTop (𝓝 L) := by
  have hf : ∀ᶠ t in atTop, HasDerivAt (fun u => Z u / u ^ 2)
      (((1 - t⁻¹) * (R t / t)) * (-(t ^ 2)⁻¹)) t := by
    filter_upwards [hd, eventually_gt_atTop 0] with t ht hp
    convert ht.div ((hasDerivAt_id' t).pow 2) (by change t ^ 2 ≠ 0; positivity) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hg : ∀ᶠ t : ℝ in atTop, HasDerivAt (fun u => u⁻¹) (-(t ^ 2)⁻¹) t :=
    (eventually_gt_atTop 0).mono fun _ ht => hasDerivAt_inv ht.ne'
  have hne : ∀ᶠ t : ℝ in atTop, -(t ^ 2)⁻¹ ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ ht => neg_ne_zero.mpr (by positivity)
  have hrat := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).mul hr
  rw [sub_zero, one_mul] at hrat
  have hlim := HasDerivAt.lhopital_zero_atTop hf hg hne hz tendsto_inv_atTop_zero
    (hrat.congr' (hne.mono fun t ht => (mul_div_cancel_right₀ _ ht).symm))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
-- END READER trace_limit

/-- The change of scale for the nth moment of the Gaussian measure in the variable
exp(-f/t), including its total mass at n = 0. -/
-- BEGIN READER gaussian_moment
theorem gaussian_moment {Z : ℝ → ℝ} {L : ℝ} (hz : Tendsto (fun t => Z t / t) atTop (𝓝 L))
    (n : ℕ) : Tendsto (fun t => Z (t / (n + 1)) / t) atTop (𝓝 (L / (n + 1))) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have ht : Tendsto (fun t : ℝ => t / (n + 1)) atTop atTop := tendsto_id.atTop_div_const hp
  apply ((hz.comp ht).div_const ((n : ℝ) + 1)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht'
  simp only [Function.comp_apply]
  field_simp
-- END READER gaussian_moment

open Polynomial in
/-- For integrations on the unit interval with eventually bounded norms, testing all
powers suffices to obtain convergence on every continuous function. -/
-- BEGIN READER continuous_tests
theorem continuous_tests
    {μ : ℝ → C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ} {ν : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ}
    {B : ℝ} (hb : ∀ᶠ t in atTop, ‖μ t‖ ≤ B)
    (hm : ∀ n : ℕ, Tendsto
      (fun t => μ t ((X ^ n : ℝ[X]).toContinuousMapOn (Icc 0 1))) atTop
      (𝓝 (ν ((X ^ n : ℝ[X]).toContinuousMapOn (Icc 0 1)))))
    (f : C(Icc (0 : ℝ) 1, ℝ)) : Tendsto (fun t => μ t f) atTop (𝓝 (ν f)) := by
  have hpoly (p : ℝ[X]) : Tendsto (fun t => μ t (p.toContinuousMapOn (Icc 0 1)))
      atTop (𝓝 (ν (p.toContinuousMapOn (Icc 0 1)))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : (p + q).toContinuousMapOn (Icc 0 1) =
          p.toContinuousMapOn (Icc 0 1) + q.toContinuousMapOn (Icc 0 1) := by
        ext x
        simp
      simp only [he, map_add]
      exact hp.add hq
    | monomial n a =>
      have he : (monomial n a).toContinuousMapOn (Icc 0 1) =
          a • (X ^ n : ℝ[X]).toContinuousMapOn (Icc 0 1) := by
        ext x
        simp
      simp only [he, map_smul, smul_eq_mul]
      exact (hm n).const_mul a
  rw [Metric.tendsto_nhds]
  intro ε he
  let D := |B| + ‖ν‖ + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 3 / D) (by positivity)
  let g := p.toContinuousMapOn (Icc 0 1)
  have hdist : dist g f * D < ε / 3 := by
    rw [dist_eq_norm]
    exact (lt_div_iff₀ hd).mp hp
  filter_upwards [hb, Metric.tendsto_nhds.1 (hpoly p) (ε / 3) (by positivity)] with t ht htg
  have hd₁ : ‖μ t‖ ≤ D := by unfold D; linarith [le_abs_self B, norm_nonneg ν]
  have hd₂ : ‖ν‖ ≤ D := by unfold D; linarith [abs_nonneg B]
  have h₁ := (μ t).dist_le_opNorm f g
  rw [dist_comm f g] at h₁
  have h₂ := ν.dist_le_opNorm g f
  change dist (μ t g) (ν g) < ε / 3 at htg
  linarith [dist_triangle4 (μ t f) (μ t g) (ν g) (ν f),
    mul_le_mul_of_nonneg_right hd₁ (dist_nonneg (x := g) (y := f)),
    mul_le_mul_of_nonneg_right hd₂ (dist_nonneg (x := g) (y := f))]
-- END READER continuous_tests

end RicciFlow.Geometry.QuadraticDensity
