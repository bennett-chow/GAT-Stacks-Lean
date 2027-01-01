/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Stability for the Gaussian characteristic-function ODE

The integrating factor exp(a s^2) on [0,1] controls the endpoint error
by the uniform defect in f' + 2 a s f. The statement holds in any real
normed vector space and uses actual one-sided derivatives on the interval.
-/

noncomputable section
open Set
namespace ODE
/-- A uniform linear ODE defect bounds the Gaussian-weighted endpoint error. -/
theorem norm_sub_exp_neg_smul_le_of_linear_defect
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a ε : ℝ} (ha : 0 ≤ a)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    (hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖f' s + (2 * a * s) • f s‖ ≤ ε) :
    ‖f 1 - Real.exp (-a) • f 0‖ ≤ ε := by
  let g : ℝ → F := fun s => Real.exp (a * s ^ 2) • f s
  let g' : ℝ → F := fun s =>
    Real.exp (a * s ^ 2) • (f' s + (2 * a * s) • f s)
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (a * t ^ 2))
        (Real.exp (a * s ^ 2) * (2 * a * s)) s := by
      convert (((hasDerivAt_id s).pow 2).const_mul a).exp using 1
      · rfl
      · simp only [Pi.pow_apply, id_eq]
        ring
    convert he.hasDerivWithinAt.smul (hf s hs) using 1
    simp only [g', smul_add, smul_smul]
  have hgb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖g' s‖ ≤ Real.exp a * ε := by
    dsimp only [g']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hex : Real.exp (a * s ^ 2) ≤ Real.exp a :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul hex (hb s hs) (norm_nonneg _) (Real.exp_nonneg _)
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hgb
  have hid : f 1 - Real.exp (-a) • f 0 =
      Real.exp (-a) • (g 1 - g 0) := by
    dsimp only [g]
    simp only [one_pow, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, Real.exp_zero, one_smul, smul_sub, smul_smul]
    rw [← Real.exp_add]
    simp
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-a) * ‖g 1 - g 0‖ ≤ Real.exp (-a) * (Real.exp a * ε) :=
      mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
    _ = ε := by rw [← mul_assoc, ← Real.exp_add]; simp
end ODE
