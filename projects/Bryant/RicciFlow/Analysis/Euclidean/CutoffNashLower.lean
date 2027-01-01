/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.SharpLogSobolevSmooth

/-! # A local lower bound for Perelman's Euclidean entropy on a captured ball -/
noncomputable section
open Set MeasureTheory Function Real
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Euclidean
private abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem neg_mul_log_le_missing {a : ℝ} (ha : 0 ≤ a) : -(a * log a) ≤ 1 - a := by
  rcases ha.eq_or_lt with rfl | h
  · simp
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) h.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at hh
  linarith

private theorem norm_fderiv_mul_sq_le {a u : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hu : DifferentiableAt ℝ u x) {δ : ℝ} (hd : 0 < δ) :
    ‖fderiv ℝ (a * u) x‖^2 ≤ (1 + δ) * (a x)^2 * ‖fderiv ℝ u x‖^2 +
      (1 + δ⁻¹) * (u x)^2 * ‖fderiv ℝ a x‖^2 := by
  have h := (ha.hasFDerivAt.mul hu.hasFDerivAt).fderiv
  have hnorm := norm_add_le ((a x) • fderiv ℝ u x) ((u x) • fderiv ℝ a x)
  simp only [norm_smul,Real.norm_eq_abs] at hnorm
  rw [show fderiv ℝ (a*u) x = (a x) • fderiv ℝ u x + (u x) • fderiv ℝ a x from h]
  have hnon := norm_nonneg ((a x) • fderiv ℝ u x + (u x) • fderiv ℝ a x)
  apply (sq_le_sq' (by linarith) hnorm).trans
  have young (A B : ℝ) : (A+B)^2 ≤ (1+δ)*A^2 + (1+δ⁻¹)*B^2 := by
    apply (mul_le_mul_iff_of_pos_left hd).mp
    have hcancel := mul_inv_cancel₀ hd.ne'
    nlinarith [sq_nonneg (δ*A-B),congrArg (· * B^2) hcancel]
  simpa only [mul_pow,sq_abs,mul_assoc] using
    young (|a x| * ‖fderiv ℝ u x‖) (|u x| * ‖fderiv ℝ a x‖)

/-- At unit parabolic scale one may cut a smooth square root of a heat density
off on a compact Euclidean window. The lost mass, cutoff energy, and the
unnormalized mass logarithm are explicit. This requires only spatial hypotheses. -/
theorem localized_sharp_logSobolev_four (u χ : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hχ : ContDiff ℝ 2 χ) (K : Set E) (hK : IsCompact K) (hs : tsupport χ ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) :
    let m := ∫ x in K, (χ x)^2 * (u x)^2
    let A := (4 : ℝ) + 2 * log (4 * π)
    0 ≤ 4 * (1 + δ) * (∫ x in K, (χ x)^2 * ‖fderiv ℝ u x‖^2) +
      4 * (1 + δ⁻¹) * (∫ x in K, (u x)^2 * ‖fderiv ℝ χ x‖^2) -
      (∫ x in K, (χ x)^2 * ((u x)^2 * log ((u x)^2))) - A * m +
      m * log m + (∫ x in K, (1 - (χ x)^2) * (u x)^2) := by
  intro m A
  let v := χ * u
  have hv : ContDiff ℝ 2 v := hχ.mul hu
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_mul_subset_left (f := χ) (g := u)).trans hs)
  have H := sharp_logSobolev_of_contDiff_two (show (0 : ℝ) < 1 by norm_num) hv hvc
  have hvK (x : E) (hx : x ∉ K) : v =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx
      ((tsupport_mul_subset_left (f := χ) (g := u)).trans hs h))
  have hmass : ∫ x, (v x)^2 = m := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
      simp [(hvK x hx).eq_of_nhds] : ∀ x ∉ K, v x ^ 2 = 0)]
    simp only [v,Pi.mul_apply,mul_pow,m]
  have hen : ∫ x, ‖gradient v x‖^2 = ∫ x in K, ‖fderiv ℝ v x‖^2 := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hvK x hx).fderiv_eq (𝕜 := ℝ)]
    simp
  have hlog : (∫ x, v x ^ 2 * log (v x ^ 2)) = ∫ x in K, v x ^ 2 * log (v x ^ 2) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [(hvK x hx).eq_of_nhds])
  have hi (f : E → ℝ) (hf : Continuous f) : IntegrableOn f K :=
    hf.continuousOn.integrableOn_compact hK
  have hgc (f : E → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (fun x => ‖fderiv ℝ f x‖^2) :=
    (hf.continuous_fderiv (by norm_num)).norm.pow 2
  have I₁ : IntegrableOn (fun x => (χ x)^2 * ‖fderiv ℝ u x‖^2) K :=
    hi _ ((hχ.continuous.pow 2).mul (hgc _ hu))
  have I₂ : IntegrableOn (fun x => (u x)^2 * ‖fderiv ℝ χ x‖^2) K :=
    hi _ ((hu.continuous.pow 2).mul (hgc _ hχ))
  have henergy : (∫ x in K, ‖fderiv ℝ v x‖^2) ≤
      (1+δ) * (∫ x in K, (χ x)^2 * ‖fderiv ℝ u x‖^2) +
      (1+δ⁻¹) * (∫ x in K, (u x)^2 * ‖fderiv ℝ χ x‖^2) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (I₁.const_mul _) (I₂.const_mul _)]
    apply integral_mono (hi _ (hgc _ hv)) ((I₁.const_mul _).add (I₂.const_mul _))
    intro x
    simpa only [v,Pi.add_apply,← mul_assoc] using
      norm_fderiv_mul_sq_le (hχ.differentiable (by norm_num) x)
      (hu.differentiable (by norm_num) x) hδ
  have I₃ : IntegrableOn (fun x => (χ x)^2 * ((u x)^2 * log ((u x)^2))) K :=
    hi _ ((hχ.continuous.pow 2).mul (continuous_mul_log.comp (hu.continuous.pow 2)))
  have I₄ : IntegrableOn (fun x => (1-(χ x)^2) * (u x)^2) K :=
    hi _ ((continuous_const.sub (hχ.continuous.pow 2)).mul (hu.continuous.pow 2))
  have hentropy : (∫ x in K, (χ x)^2 * ((u x)^2 * log ((u x)^2))) -
      (∫ x in K, (1-(χ x)^2) * (u x)^2) ≤ ∫ x in K, v x ^ 2 * log (v x ^ 2) := by
    rw [← integral_sub I₃ I₄]
    apply integral_mono (I₃.sub I₄) (hi _ (continuous_mul_log.comp (hv.continuous.pow 2)))
    intro x
    change (χ x)^2 * ((u x)^2 * log ((u x)^2)) - (1-(χ x)^2)*(u x)^2 ≤
      (χ x * u x)^2 * log ((χ x * u x)^2)
    by_cases hz : χ x = 0
    · simp [hz,sq_nonneg]
    by_cases h₀ : u x = 0
    · simp [h₀]
    rw [mul_pow,log_mul (pow_ne_zero _ hz) (pow_ne_zero _ h₀)]
    nlinarith [mul_le_mul_of_nonneg_right
      (neg_mul_log_le_missing (sq_nonneg (χ x))) (sq_nonneg (u x))]
  rw [hmass,hen,hlog] at H
  norm_num only [Nat.cast_ofNat, mul_one] at H
  dsimp [A]
  linarith only [H,hentropy,mul_le_mul_of_nonneg_left henergy (by norm_num : (0:ℝ) ≤ 4)]

end RicciFlow.Analysis.Euclidean
