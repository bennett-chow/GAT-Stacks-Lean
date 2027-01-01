/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Cauchy transform inverts `∂̄`

Source: `foundations/local-dolbeault-lemma.html`, sections `#cauchy-transform` and
`#differentiate`.

Let `f : ℂ → ℂ` be `C¹` (over `ℝ`) with compact support, and let `dA` be area measure on `ℂ`.
Put `u(z) = ∫ f(z - η) / η dA(η)`; after the area-preserving substitution `η = z - ζ` this is
`∫ f(ζ) / (z - ζ) dA(ζ)`, which is `π` times the page's Cauchy transform
`(1/π) ∫ f(ζ) / (z - ζ) dA(ζ)`. The Wirtinger operator is `∂̄ = ½ (∂ₓ + i ∂_y)`, so that
`∂̄ z̄ = 1`; in Lean, `∂̄u(z) = ½ (Du(z) 1 + i · Du(z) i)` with `Du(z)` the real derivative.

The main theorem `dbar_integral_div` states `∂̄u = π f`. Dividing by `π` gives the page's
statement `∂̄ ((1/π) ∫ f(ζ)/(z - ζ) dA(ζ)) = f`.

Proof. By `fderiv_integral_div` one may differentiate under the integral sign, so
`∂̄u(z) = ∫ (∂̄f)(z - η) / η dA(η)`. With `F(η) = f(z - η)` we have `∂̄F(η) = -(∂̄f)(z - η)`,
so it suffices to show `∫ ∂̄F(η) / η dA(η) = -π F(0)` (`integral_dbar_div`). Write
`η = r e^{iθ}`, `dA = r dr dθ`, with `r > 0` and `θ ∈ (-π, π)`. For a real-linear map `L`
and `|w| = 1`, `½ (L 1 + i L i) / w = ½ L w + ½ i L (i w)` (`dbar_div_eq`). With
`w = e^{iθ}` and `L = DF(r e^{iθ})` the polar integrand `r · ∂̄F(η) / η` becomes
`½ ∂_r [F(r e^{iθ})] + (i / 2r) ∂_θ [F(r e^{iθ})]`.
The first term integrates in `r` over `(0, ∞)` to `-½ F(0)`, by the fundamental theorem of
calculus and compact support; then the `θ`-integral gives `-π F(0)`. The second term
integrates in `θ` over `(-π, π)` to zero for each `r > 0`, because `e^{iπ} = e^{-iπ}`.
Both terms are continuous in `(r, θ)` and vanish for `r` beyond the support, so Fubini applies.
No cut-off near `η = 0` is needed: the factor `r` of the area element cancels `|1/η|`.
-/

namespace RicciFlow.Complex.CauchyTransformDbar

open MeasureTheory Set Filter Topology
open RicciFlow.Complex.CauchyTransform
open _root_.Complex (I)

/-- **Wirtinger algebra on the unit circle.** For a real-linear map `L : ℂ → ℂ` put
`∂̄L = ½ (L 1 + i L i)`. If `|w| = 1` then `∂̄L / w = ½ L w + ½ i L (i w)`. Writing
`w = x + i y`, the right side is `½ (x - i y)(L 1 + i L i) = w̄ ∂̄L`, and `w̄ = 1/w` because
`x² + y² = 1`; this is where `|w| = 1` is used. -/
theorem dbar_div_eq (L : ℂ →L[ℝ] ℂ) (w : ℂ) (hw : ‖w‖ = 1) :
    (1 / 2 : ℂ) * (L 1 + I * L I) / w = (1 / 2 : ℂ) * (L w + I * L (I * w)) := by
  have hL : ∀ x y : ℝ, L ((x : ℂ) + y * I) = x * L 1 + y * L I := by
    intro x y
    have h : ((x : ℂ) + y * I) = x • (1 : ℂ) + y • I := by simp [_root_.Complex.real_smul]
    rw [h, map_add, map_smul, map_smul, _root_.Complex.real_smul, _root_.Complex.real_smul]
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  set x := w.re
  set y := w.im
  have h1 : x * x + y * y = 1 := by
    rw [← _root_.Complex.normSq_apply, ← _root_.Complex.sq_norm, hw, one_pow]
  have hn : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by
    rw [sq, sq]; exact_mod_cast h1
  have hwxy : w = x + y * I := (_root_.Complex.re_add_im w).symm
  have e1 : L w = x * L 1 + y * L I := by rw [← hL, ← hwxy]
  have e2 : L (I * w) = (-y : ℝ) * L 1 + x * L I := by
    rw [← hL]; congr 1; apply _root_.Complex.ext <;> simp [x, y]
  rw [e1, e2, div_eq_iff hw0]
  push_cast
  linear_combination (-(1 / 2 : ℂ) * ((x - I * y) * L 1 + (y + I * x) * L I)) * hwxy +
    (-(1 / 2 : ℂ) * L 1 - (1 / 2 : ℂ) * I * L I) * hn +
    ((1 / 2 : ℂ) * L 1 * y ^ 2 - (1 / 2 : ℂ) * L I * x * y) * _root_.Complex.I_sq

/-- The point `e^{iθ}` of the unit circle. -/
private lemma polarCoord_symm_eq (p : ℝ × ℝ) :
    _root_.Complex.polarCoord.symm p = (p.1 : ℂ) * _root_.Complex.exp (p.2 * I) := by
  rw [_root_.Complex.polarCoord_symm_apply, _root_.Complex.exp_mul_I, ← _root_.Complex.ofReal_cos,
    ← _root_.Complex.ofReal_sin]

private lemma hasDerivAt_exp_mul_I (θ : ℝ) :
    HasDerivAt (fun t : ℝ => _root_.Complex.exp (t * I)) (I * _root_.Complex.exp (θ * I)) θ := by
  have h := (((hasDerivAt_id' θ).ofReal_comp).mul_const I).cexp
  convert h using 1
  push_cast
  ring

/-- **The Cauchy kernel inverts `∂̄` at the origin.** If `F : ℂ → ℂ` is `C¹` over `ℝ` with
compact support, then `∫ ∂̄F(η) / η dA(η) = -π F(0)`, where `∂̄F = ½ (DF · 1 + i DF · i)`.
Compact support makes the radial integral of `∂_r F(r e^{iθ})` equal to `-F(0)`; `C¹` gives
the fundamental theorem of calculus in `r` and in `θ` and the continuity used by Fubini. -/
theorem integral_dbar_div (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) :
    (∫ η : ℂ, (1 / 2 : ℂ) * (fderiv ℝ F η 1 + I * fderiv ℝ F η I) / η) =
      -((Real.pi : ℂ) * F 0) := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hFz : ∀ x : ℂ, R < ‖x‖ → F x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
  have hDz : ∀ x : ℂ, R < ‖x‖ → fderiv ℝ F x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun h => by
      have := hR h; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
  have hDc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hFd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    ((hF.differentiable one_ne_zero) x).hasFDerivAt
  set E : ℝ → ℂ := fun t => _root_.Complex.exp (t * I) with hE
  have hEn : ∀ t, ‖E t‖ = 1 := fun t => _root_.Complex.norm_exp_ofReal_mul_I t
  have hE0 : ∀ t, E t ≠ 0 := fun t => _root_.Complex.exp_ne_zero _
  have hEc : Continuous E := by fun_prop
  have hnorm : ∀ r t : ℝ, ‖(r : ℂ) * E t‖ = |r| := fun r t => by
    rw [norm_mul, hEn, mul_one, _root_.Complex.norm_real, Real.norm_eq_abs]
  set A : ℝ × ℝ → ℂ := fun p => (1 / 2 : ℂ) * fderiv ℝ F ((p.1 : ℂ) * E p.2) (E p.2) with hA
  set B : ℝ × ℝ → ℂ :=
    fun p => (1 / 2 : ℂ) * (I * fderiv ℝ F ((p.1 : ℂ) * E p.2) (I * E p.2)) with hB
  have hAc : Continuous A := by
    simp only [hA]
    exact continuous_const.mul ((hDc.comp (by fun_prop)).clm_apply (hEc.comp continuous_snd))
  have hBc : Continuous B := by
    simp only [hB]
    exact continuous_const.mul (continuous_const.mul ((hDc.comp (by fun_prop)).clm_apply
      (continuous_const.mul (hEc.comp continuous_snd))))
  have hAz : ∀ p : ℝ × ℝ, R < |p.1| → A p = 0 := fun p hp => by
    simp only [hA, hDz ((p.1 : ℂ) * E p.2) (by rw [hnorm]; exact hp)]
    simp
  have hBz : ∀ p : ℝ × ℝ, R < |p.1| → B p = 0 := fun p hp => by
    simp only [hB, hDz ((p.1 : ℂ) * E p.2) (by rw [hnorm]; exact hp)]
    simp
  have hT : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hK : IsCompact (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  have hout : ∀ p ∈ polarCoord.target \ Icc 0 R ×ˢ Icc (-Real.pi) Real.pi, R < |p.1| := by
    rintro p ⟨⟨h1, h2⟩, h3⟩
    rw [abs_of_pos h1]
    by_contra h
    exact h3 ⟨⟨le_of_lt h1, not_lt.mp h⟩, Ioo_subset_Icc_self h2⟩
  have hAi : IntegrableOn A polarCoord.target :=
    (ContinuousOn.integrableOn_compact hK hAc.continuousOn).of_forall_sdiff_eq_zero
      polarCoord.open_target.measurableSet fun p hp => hAz p (hout p hp)
  have hBi : IntegrableOn B polarCoord.target :=
    (ContinuousOn.integrableOn_compact hK hBc.continuousOn).of_forall_sdiff_eq_zero
      polarCoord.open_target.measurableSet fun p hp => hBz p (hout p hp)
  -- Step 1: polar coordinates and the pointwise decomposition.
  rw [← _root_.Complex.integral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target, p.1 • ((1 / 2 : ℂ) * (fderiv ℝ F
      (_root_.Complex.polarCoord.symm p) 1 + I * fderiv ℝ F (_root_.Complex.polarCoord.symm p) I) /
        _root_.Complex.polarCoord.symm p) = A p + B p := by
    intro p hp
    have hr : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < p.1 from hp.1).ne'
    rw [polarCoord_symm_eq, _root_.Complex.real_smul]
    calc (p.1 : ℂ) * ((1 / 2 : ℂ) * (fderiv ℝ F (↑p.1 * E p.2) 1 +
          I * fderiv ℝ F (↑p.1 * E p.2) I) / (↑p.1 * E p.2))
        = (1 / 2 : ℂ) * (fderiv ℝ F (↑p.1 * E p.2) 1 +
          I * fderiv ℝ F (↑p.1 * E p.2) I) / E p.2 := by
          field_simp [hE0 p.2]
      _ = A p + B p := by
          rw [dbar_div_eq _ _ (hEn p.2)]; simp only [hA, hB]; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpt, integral_add hAi hBi]
  -- Step 2: the radial term.
  have hAint : ∫ p in polarCoord.target, A p = -((Real.pi : ℂ) * F 0) := by
    have hAi' := hAi
    rw [IntegrableOn, hT, Measure.volume_eq_prod, ← Measure.prod_restrict] at hAi'
    rw [hT, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hAi']
    have hin : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), A (r, θ) = -((1 / 2 : ℂ) * F 0) := by
      intro θ
      have hder : ∀ r ∈ Ioi (0 : ℝ),
          HasDerivAt (fun s : ℝ => (1 / 2 : ℂ) * F (s * E θ)) (A (r, θ)) r := by
        intro r _
        have hp : HasDerivAt (fun s : ℝ => (s : ℂ) * E θ) (E θ) r := by
          have := ((hasDerivAt_id r).ofReal_comp).mul_const (E θ)
          simpa using this
        exact ((hFd _).comp_hasDerivAt r hp).const_mul (1 / 2 : ℂ)
      have hint : IntegrableOn (fun r : ℝ => A (r, θ)) (Ioi 0) :=
        (ContinuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := R))
          (hAc.comp (Continuous.prodMk_left θ)).continuousOn).of_forall_sdiff_eq_zero
          measurableSet_Ioi
          fun r hr => hAz _ (by
            rw [abs_of_pos hr.1]; by_contra h; exact hr.2 ⟨le_of_lt hr.1, not_lt.mp h⟩)
      have hlim : Tendsto (fun s : ℝ => (1 / 2 : ℂ) * F (s * E θ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (max R 0)] with s hs
        have hsR : R < ‖(s : ℂ) * E θ‖ := by
          rw [hnorm, abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hs)]
          exact lt_of_le_of_lt (le_max_left _ _) hs
        rw [hFz _ hsR, mul_zero]
      rw [integral_Ioi_of_hasDerivAt_of_tendsto
        (by fun_prop : Continuous fun s : ℝ => (1 / 2 : ℂ) * F (s * E θ)).continuousWithinAt
        hder hint hlim]
      simp
    simp_rw [hin]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      _root_.Complex.real_smul]
    push_cast
    ring
  -- Step 3: the angular term.
  have hBint : ∫ p in polarCoord.target, B p = 0 := by
    have hBi' := hBi
    rw [IntegrableOn, hT, Measure.volume_eq_prod, ← Measure.prod_restrict] at hBi'
    rw [hT, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hBi']
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero _ _)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show 0 < r from hr).ne'
    have hder : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => I / (2 * r) * F (r * E t)) (B (r, θ)) θ := by
      intro θ _
      have hp : HasDerivAt (fun t : ℝ => (r : ℂ) * E t) ((r : ℂ) * (I * E θ)) θ :=
        (hasDerivAt_exp_mul_I θ).const_mul _
      have hs : fderiv ℝ F ((r : ℂ) * E θ) ((r : ℂ) * (I * E θ)) =
          (r : ℂ) * fderiv ℝ F ((r : ℂ) * E θ) (I * E θ) := by
        have h0 := (fderiv ℝ F ((r : ℂ) * E θ)).map_smul r (I * E θ)
        rwa [_root_.Complex.real_smul, _root_.Complex.real_smul] at h0
      have h : HasDerivAt (fun t : ℝ => I / (2 * r) * F (r * E t)) _ θ :=
        ((hFd _).comp_hasDerivAt θ hp).const_mul (I / (2 * r))
      rw [hs] at h
      convert h using 1
      change (1 / 2 : ℂ) * (I * fderiv ℝ F ((r : ℂ) * E θ) (I * E θ)) = _
      field_simp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos]), intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hBc.comp (Continuous.prodMk_right r)).intervalIntegrable _ _)]
    have hEpi : E Real.pi = E (-Real.pi) := by
      simp only [hE, _root_.Complex.ofReal_neg, neg_mul, _root_.Complex.exp_pi_mul_I,
        _root_.Complex.exp_neg_pi_mul_I]
    rw [hEpi, sub_self]
  rw [hAint, hBint, add_zero]

/-- **`∂̄` of the Cauchy transform.** If `f : ℂ → ℂ` is `C¹` over `ℝ` with compact support and
`u(z) = ∫ f(z - η) / η dA(η)`, then `∂̄u(z) = ½ (Du(z) 1 + i · Du(z) i) = π f(z)` for every `z`.
Equivalently `(1/π) u = (1/π) ∫ f(ζ)/(z - ζ) dA(ζ)` solves `∂̄ v = f`. `C¹` and compact support
are used to differentiate under the integral sign (`fderiv_integral_div`) and in
`integral_dbar_div`. -/
theorem dbar_integral_div (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    (z : ℂ) :
    (1 / 2 : ℂ) * (fderiv ℝ (fun w : ℂ => ∫ η : ℂ, f (w - η) / η) z 1 +
        _root_.Complex.I * fderiv ℝ (fun w : ℂ => ∫ η : ℂ, f (w - η) / η) z _root_.Complex.I) =
      (Real.pi : ℂ) * f z := by
  obtain ⟨_, hfd⟩ := fderiv_integral_div f hf hcs z
  rw [hfd 1, hfd I]
  have hint : ∀ v : ℂ, Integrable (fun η : ℂ => fderiv ℝ f (z - η) v / η) := by
    intro v
    have hgc : HasCompactSupport (fun w : ℂ => fderiv ℝ f w v) :=
      (hcs.fderiv (𝕜 := ℝ)).mono fun w hw h => hw (by simp [h])
    have h := hgc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_inv
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) z
    simpa [ConvolutionExistsAt, div_eq_inv_mul] using h
  set F : ℂ → ℂ := fun η => f (z - η) with hFdef
  have hFc : ContDiff ℝ 1 F := hf.comp (contDiff_const.sub contDiff_id)
  have hFcs : HasCompactSupport F := by
    simpa [F, Function.comp_def] using hcs.comp_homeomorph (Homeomorph.subLeft z)
  have hDF : ∀ η v, fderiv ℝ F η v = -(fderiv ℝ f (z - η) v) := by
    intro η v
    have h : HasFDerivAt F ((fderiv ℝ f (z - η)).comp (-ContinuousLinearMap.id ℝ ℂ)) η :=
      ((hf.differentiable one_ne_zero) (z - η)).hasFDerivAt.comp η
        ((hasFDerivAt_id η).const_sub z)
    rw [h.fderiv]
    simp
  have key := integral_dbar_div F hFc hFcs
  have e : (fun η : ℂ => (1 / 2 : ℂ) * (fderiv ℝ F η 1 + I * fderiv ℝ F η I) / η) =
      fun η => (-(1 / 2 : ℂ)) * (fderiv ℝ f (z - η) 1 / η) +
        (-(1 / 2 : ℂ) * I) * (fderiv ℝ f (z - η) I / η) := by
    funext η
    rw [hDF, hDF]
    ring
  rw [e, integral_add ((hint 1).const_mul _) ((hint I).const_mul _), integral_const_mul,
    integral_const_mul] at key
  simp only [F, sub_zero] at key
  linear_combination -key

end RicciFlow.Complex.CauchyTransformDbar
