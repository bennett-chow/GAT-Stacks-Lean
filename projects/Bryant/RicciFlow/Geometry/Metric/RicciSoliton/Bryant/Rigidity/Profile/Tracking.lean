/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Translations

/-! # Phase tracking for the Bryant scalar equation

For the normalized reference profile, a scalar with exponentially small ODE residual
converges exponentially to exactly one translate. The proof follows the inverse-profile
method of the manuscript, Lemma "Tracking a translated scalar profile".
-/

noncomputable section
open Set Filter Topology
namespace BryantBlueprint

private theorem phase_derivative_identity {v p q r w : ℝ}
    (hv : v ≠ 1) (hr : r ≠ 0) (he : scalarResidual v r w = 0) :
    q - w * (r⁻¹ * p) =
      -((1 + (2 / 3) * v + (2 / 3) * (p + r)) / (1 - v) + w / r) *
        (p - r) + scalarResidual v p q / (1 - v) := by
  have hn : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hw : w = -(r + (2 / 3) * (v ^ 2 + v * r + r ^ 2)) / (1 - v) := by
    rw [eq_div_iff hn]
    dsimp [scalarResidual] at he
    linarith
  rw [hw]
  dsimp [scalarResidual]
  field_simp
  ring

namespace ReferenceScalar

variable {B : ℝ → ℝ} (h : ReferenceScalar B)

include h

/-- An exponentially small error in the potential coordinate gives the same type of error
in scalar curvature, since the model slope is bounded on a tail. -/
theorem expSmall_scalar_of_phase {z : ℝ → ℝ} {c : ℝ} (hz : Tendsto z atTop atTop)
    (hc : ExpSmall (fun s => z s - s - c)) :
    ExpSmall (fun s => B (z s) - B (s + c)) := by
  have hsmall := h.slope_zero.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and hsmall)
  apply hc.of_eventually_abs_le_mul (K := 1) zero_lt_one
  filter_upwards [hz.eventually_ge_atTop T, eventually_ge_atTop (T - c)] with s hs ht
  have hl := (convex_Ici T).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h.hasDeriv (hT x hx).1).differentiableAt)
    (fun x hx => (hT x hx).2.le) (x := s + c) (by exact show T ≤ s + c by linarith)
    (y := z s) hs
  simpa only [Real.norm_eq_abs, sub_add_eq_sub_sub] using hl

/-- The scalar-tracking contract for a smooth strictly decreasing normalized Bryant scalar
satisfying the exact scalar ODE and its leading asymptotic. -/
theorem scalarTracking : ScalarTracking B := by
  intro T F hF hr hleading hp hres
  let p := deriv B
  let z := fun s => Function.invFunOn B (Ioi 0) (F s)
  let Z := fun s => deriv F s - p (z s)
  let a := fun s => (1 + (2 / 3) * F s + (2 / 3) * (deriv F s + p (z s))) /
    (1 - F s) + deriv p (z s) / p (z s)
  let e := fun s => scalarResidual (F s) (deriv F s) (deriv (deriv F) s) / (1 - F s)
  have h0 := tendsto_zero_of_mul_argument hleading
  have hrange : ∀ᶠ s in atTop, F s ∈ Ioo 0 1 :=
    (eventually_gt_atTop T).mono fun s hs => hr s hs
  have hz : Tendsto z atTop atTop := h.inverse_atTop h0 hrange
  have hpos : ∀ᶠ s in atTop, 0 < z s := hrange.mono fun _ hs => h.inverse_pos hs
  have hval : ∀ᶠ s in atTop, B (z s) = F s := hrange.mono fun _ hs => h.value_inverse hs
  have hzleading : Tendsto (fun s => z s * F s) atTop (𝓝 (3 / 2)) := by
    apply (h.leading.comp hz).congr'
    filter_upwards [hval] with s hs
    change z s * B (z s) = _
    rw [hs]
  have hratio : Tendsto (fun s => s / z s) atTop (𝓝 1) := by
    have hh := hleading.div hzleading (by norm_num)
    rw [div_self (by norm_num : (3 / 2 : ℝ) ≠ 0)] at hh
    apply hh.congr'
    filter_upwards [hrange] with s hs
    change (s * F s) / (z s * F s) = _
    exact mul_div_mul_right _ _ hs.1.ne'
  have hps := h.weighted_slope_along hz hratio
  have hdzlim : Tendsto (fun s => deriv p (z s) / p (z s)) atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := h.weighted_derivative_limits
    have hh := (h2.comp hz).div (h1.comp hz) (by norm_num)
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [hpos] with s hs
    change (z s ^ 2 * deriv p (z s)) / (z s ^ 2 * p (z s)) = _
    exact mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')
  have ha : Tendsto a atTop (𝓝 1) := by
    have hsum := hp.add (h.slope_zero.comp hz)
    have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul (2 / 3 : ℝ))).add
      (hsum.const_mul (2 / 3 : ℝ))
    have hh := (hnum.div ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)).add hdzlim
    simpa [a, p, Pi.div_def, Function.comp_def] using hh
  have he : ExpSmall e := by
    apply hres.of_eventually_abs_le_mul (K := 2) (by norm_num)
    filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    change |scalarResidual _ _ _ / (1 - F s)| ≤ 2 * |scalarResidual _ _ _|
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 - F s), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (scalarResidual (F s) (deriv F s) (deriv (deriv F) s)),
      mul_nonneg (abs_nonneg (scalarResidual (F s) (deriv F s) (deriv (deriv F) s)))
        (show 0 ≤ 1 - 2 * F s by linarith)]
  have hdF (s : ℝ) (hs : T < s) : HasDerivAt F (deriv F s) s :=
    ((hF s hs).contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by decide) |>.hasDerivAt
  have hdz (s : ℝ) (hs : T < s) : HasDerivAt z ((p (z s))⁻¹ * deriv F s) s :=
    (h.hasDeriv_inverse (hr s hs)).comp s (hdF s hs)
  have hZ : ExpSmall Z := by
    refine expSmall_of_damping (a := a) (α := 1 / 2) (by norm_num) ?_ ?_ he
    · exact (ha.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ hs => hs.le
    · filter_upwards [eventually_gt_atTop T, hpos, hval] with s hs hzpos hzval
      have hF' : ContDiffOn ℝ 1 (deriv F) (Ioi T) := hF.deriv_of_isOpen isOpen_Ioi (by decide)
      have hdF' := ((hF' s hs).contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by decide)
      have hmodel := h.equation _ hzpos
      rw [hzval] at hmodel
      have hh := hdF'.hasDerivAt.sub ((h.hasDeriv_slope hzpos).comp s (hdz s hs))
      exact hh.congr_deriv (phase_derivative_identity (hr s hs).2.ne
        (h.slope_neg _ hzpos).ne hmodel)
  let q := fun s => z s - s
  let v := fun s => Z s / p (z s)
  have hv : ExpSmall v := by
    apply (hZ.pow_mul 2).of_eventually_abs_le_mul (K := 1) zero_lt_one
    have hx := hps.eventually (gt_mem_nhds (by norm_num : -(3 / 2 : ℝ) < -1))
    filter_upwards [hx, hpos] with s hs hzpos
    change s ^ 2 * p (z s) < -1 at hs
    rw [one_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    change |Z s / p (z s)| ≤ _
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (h.slope_neg _ hzpos).ne)]
    rw [abs_of_neg (h.slope_neg _ hzpos)]
    nlinarith [mul_nonneg (abs_nonneg (Z s)) (show 0 ≤ -(s ^ 2 * p (z s)) - 1 by linarith)]
  have hdq : ∀ᶠ s in atTop, HasDerivAt q (v s) s := by
    filter_upwards [eventually_gt_atTop T, hpos] with s hs hzpos
    apply ((hdz s hs).sub (hasDerivAt_id s)).congr_deriv
    dsimp [v, Z]
    have hpz : p (z s) ≠ 0 := (h.slope_neg _ hzpos).ne
    field_simp [hpz]
  obtain ⟨c, hc, hex⟩ := exists_limit_expSmall_of_derivative hdq hv
  have hscalar : ExpSmall (fun s => F s - B (s + c)) := by
    apply (h.expSmall_scalar_of_phase hz hex).of_eventually_abs_le_mul (K := 1) zero_lt_one
    filter_upwards [hval] with s hs
    rw [one_mul, hs]
  exact ⟨c, hc, hscalar, fun _ hd => h.unique_matching hscalar hd⟩

end ReferenceScalar
end BryantBlueprint
