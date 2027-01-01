/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogLine
import OriginalPlaneDensitySources

/-! # The actual projective logarithm on horizontal directions -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Interpolate the ordinary and compressed homogeneous potentials.
The sum of real Hessians is four times the Hermitian coefficient.
The center enters only through its unit lift. -/
def nativeProjectiveLeviContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
    ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1,
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
    let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
      s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
    let Q := fderiv ℝ (fderiv ℝ F) z
    let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
    ContDiffAt ℝ ∞ F z ∧
    H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
    (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H

open Complex

private theorem norm_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z v : E) (r : ℝ) :
    ‖z + r • v‖ ^ 2 = ‖z‖ ^ 2 + 2 * r * (inner ℂ z v).re + r ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right_eq_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, RCLike.re_eq_complex_re]
  rw [Complex.real_smul, mul_re, ofReal_re, ofReal_im]
  ring

private theorem project_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z v w : E) (hz : ‖z‖ = 1) (hv : inner ℂ z v = 0) (hw : ‖w‖ = 1) :
    ‖inner ℂ v w‖ ^ 2 ≤ (1 - ‖inner ℂ z w‖ ^ 2) * ‖v‖ ^ 2 := by
  let y := w - inner ℂ z w • z
  have hy : ‖y‖ ^ 2 = 1 - ‖inner ℂ z w‖ ^ 2 := by
    unfold y
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hw, hz, inner_smul_right,
      ← inner_conj_symm w z, RCLike.mul_conj, RCLike.re_eq_complex_re]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ofReal_re, mul_one]
    ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) y v) 2
  rw [mul_pow, hy] at hh
  unfold y at hh
  rw [inner_sub_left, inner_smul_left, hv, mul_zero, sub_zero, norm_inner_symm] at hh
  exact hh

private theorem real_coefficient (s c x R L δ : ℝ) (p : ℂ) (h : 0 < δ)
    (he : δ = 1 - c * x) (hp : ‖p‖ ^ 2 = R * x) :
    (((1 - s) * (2 * L) + s * (2 * (L - c * R) / δ - 4 * (-c * p.re) ^ 2 / δ ^ 2)) +
      ((1 - s) * (2 * L) + s * (2 * (L - c * R) / δ - 4 * (-c * -p.im) ^ 2 / δ ^ 2))) / 4 =
      (1 - s + s / δ) * L - s * c / δ ^ 2 * R := by
  have hh := sq_norm_sub_sq_re p
  rw [hp] at hh
  rw [mul_pow (-c) (-p.im), neg_sq p.im, ← hh]
  field_simp
  rw [he]
  ring

/-- Pair the two real directions before estimating the projection.
The first jets recover the full squared complex contraction. -/
theorem native_projective_levi : nativeProjectiveLeviContract := by
  intro E _ _ z v w hz hv hw t ht ht' s hs c δ F Q H
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ ht.le ht')
  have hx : ‖inner ℂ z w‖ ^ 2 ≤ 1 := by
    have hh := norm_inner_le_norm (𝕜 := ℂ) z w
    rw [hz, hw, mul_one] at hh
    exact pow_le_one₀ (norm_nonneg _) hh
  have hδ : 0 < δ := by
    have hh := mul_le_of_le_one_right hc hx
    unfold δ
    exact sub_pos.mpr (hh.trans_lt (sub_lt_self 1 (sq_pos_of_pos ht)))
  have hf : ContDiffAt ℝ ∞ F z := by
    have h1 : ContDiffAt ℝ ∞ (fun y : E => ‖y‖ ^ 2) z := (contDiff_norm_sq ℂ).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : E => ‖inner ℂ w y‖ ^ 2) z :=
      (contDiffAt_const.inner ℂ contDiffAt_id).norm_sq ℂ
    refine (contDiffAt_const.mul (h1.log ?_)).add
      (contDiffAt_const.mul ((h1.sub (contDiffAt_const.mul h2)).log ?_))
    · simp [hz]
    · simpa only [hz, one_pow, norm_inner_symm w z] using hδ.ne'
  let P := fun d => inner ℂ (inner ℂ w z) (inner ℂ w d)
  have line (d : E) (hd : inner ℂ z d = 0) :
      Q d d = (1 - s) * (2 * ‖d‖ ^ 2) + s * (2 * (‖d‖ ^ 2 - c * ‖inner ℂ w d‖ ^ 2) /
        δ - 4 * (-c * (P d).re) ^ 2 / δ ^ 2) := by
    refine native_log_line F z d s _ δ _ _ (hf.of_le (by simp)) hδ ?_
    intro r
    unfold F
    rw [norm_line z d, hz, hd, inner_add_right, inner_smul_right_eq_smul, norm_line,
      norm_inner_symm w z]
    simp only [one_pow, zero_re, mul_zero, add_zero]
    unfold δ P
    rw [norm_inner_symm z w]
    ring_nf
  have ha : H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 := by
    have hi : inner ℂ z (I • v) = 0 := by rw [inner_smul_right, hv, mul_zero]
    have hj : (P (I • v)).re = -(P v).im := by
      unfold P
      rw [inner_smul_right, ← smul_eq_mul, inner_smul_right]
      simp
    unfold H
    rw [line v hv, line _ hi, hj, norm_smul, norm_I, one_mul, inner_smul_right,
      norm_mul, norm_I, one_mul, norm_inner_symm w v]
    apply real_coefficient s c (‖inner ℂ z w‖ ^ 2) _ _ δ _ hδ rfl
    simp only [P, RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow,
      norm_inner_symm w v, norm_inner_symm w z]
  refine ⟨hf, ha, ?_⟩
  rw [ha]
  have hh := mul_le_mul_of_nonneg_left (project_bound z v w hz hv hw)
    (show 0 ≤ s * c from mul_nonneg hs.1 hc)
  field_simp
  unfold δ
  unfold c at *
  linarith only [hh]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projective_levi))

end DifferentialGeometry.PDE.RicciFlow
end
